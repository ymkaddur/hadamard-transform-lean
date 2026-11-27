import Mathlib

/-!
# The Walsh–Hadamard transform: orthogonality, fast factorization, operation count, incoherence

Index set `𝔹ᵏ = Fin k → Bool`, `n = 2ᵏ`. The Walsh–Hadamard matrix is
`H u v = ∏ᵢ s(uᵢ, vᵢ)` with `s(a, b) = -1` if `a ∧ b` and `1` otherwise, and
`(H x) u = Σ_v H u v · x v`. Every claim is labelled:

* **[L] orthogonality**: `Σ_v H u v · H u' v = 2ᵏ [u = u']` (`walsh_orth`), hence
  `H (H x) = 2ᵏ x` (`hadamard_hadamard`) and **Parseval** `Σ_u (H x)_u² = 2ᵏ Σ_v x_v²`
  (`parseval`): `H/√n` is orthogonal;
* **[L] fast transform without the matrix**: the butterfly recursion
  `y₀ = x₀ + x₁`, `y₁ = x₀ − x₁`, then `H_k` on each half, equals the dense transform
  (`fwht_eq_hadamard`). It uses exactly `k · 2ᵏ` additions or subtractions and no
  multiplication (`fwhtAdds_eq`), against `2ᵏ (2ᵏ − 1)` additions for the dense product with
  `±1` entries (`fwht_lt_dense` for `k ≥ 2`);
* **[L] incoherence**: `|(H x)_u| ≤ Σ_v |x_v|` (`abs_hadamard_le`), and a spike is spread
  perfectly: `|(H e_w)_u| = 1` for all `u` (`hadamard_spike`). So after normalization by `√n`,
  a unit spike has all coordinates of size `1/√n`.
-/

namespace WalshHadamard

open Finset

/-- `s(a, b) = -1` if `a ∧ b`, else `1`. -/
def s (a b : Bool) : ℝ := if (a && b) then -1 else 1

/-- Walsh–Hadamard entry `H u v = ∏ᵢ s(uᵢ, vᵢ)`. -/
def walsh {k : ℕ} (u v : Fin k → Bool) : ℝ := ∏ i, s (u i) (v i)

/-- Dense Walsh–Hadamard transform. -/
def hadamard {k : ℕ} (x : (Fin k → Bool) → ℝ) (u : Fin k → Bool) : ℝ := ∑ v, walsh u v * x v

theorem s_symm (a b : Bool) : s a b = s b a := by cases a <;> cases b <;> rfl

theorem walsh_symm {k : ℕ} (u v : Fin k → Bool) : walsh u v = walsh v u := by
  unfold walsh; exact Finset.prod_congr rfl fun i _ => s_symm _ _

theorem abs_s (a b : Bool) : |s a b| = 1 := by cases a <;> cases b <;> simp [s]

theorem abs_walsh {k : ℕ} (u v : Fin k → Bool) : |walsh u v| = 1 := by
  unfold walsh; rw [Finset.abs_prod]; simp [abs_s]

theorem sum_s_mul_s (a a' : Bool) : ∑ b : Bool, s a b * s a' b = if a = a' then 2 else 0 := by
  cases a <;> cases a' <;> norm_num [s]

/-- **[L] Orthogonality of the rows.** -/
theorem walsh_orth {k : ℕ} (u u' : Fin k → Bool) :
    ∑ v, walsh u v * walsh u' v = if u = u' then (2 : ℝ) ^ k else 0 := by
  unfold walsh
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => s (u i) b * s (u' i) b)]
  simp_rw [sum_s_mul_s]
  by_cases h : u = u'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ u' i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **[L] `H` is an involution up to the factor `2ᵏ`.** -/
theorem hadamard_hadamard {k : ℕ} (x : (Fin k → Bool) → ℝ) (w : Fin k → Bool) :
    hadamard (hadamard x) w = 2 ^ k * x w := by
  unfold hadamard
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ v, ∑ u, walsh w u * (walsh u v * x v) = (if w = v then (2 : ℝ) ^ k else 0) * x v := by
    intro v
    rw [← walsh_orth w v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [walsh_symm u v]; ring
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **[L] Parseval**: `Σ_u (H x)_u² = 2ᵏ Σ_v x_v²`. -/
theorem parseval {k : ℕ} (x : (Fin k → Bool) → ℝ) :
    ∑ u, hadamard x u ^ 2 = 2 ^ k * ∑ v, x v ^ 2 := by
  have h : ∀ u, hadamard x u ^ 2 = ∑ v, ∑ w, x v * x w * (walsh u v * walsh u w) := by
    intro u
    unfold hadamard
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ v, ∑ u, ∑ w, x v * x w * (walsh u v * walsh u w) = 2 ^ k * x v ^ 2 := by
    intro v
    rw [Finset.sum_comm]
    have h3 : ∀ w, ∑ u, x v * x w * (walsh u v * walsh u w) =
        x v * x w * (if v = w then (2 : ℝ) ^ k else 0) := by
      intro w
      rw [← Finset.mul_sum, ← walsh_orth v w]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [walsh_symm u v, walsh_symm u w]
    simp_rw [h3, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp_rw [h2, ← Finset.mul_sum]

/-! ## The fast transform -/

/-- First half `y₀ v = x(0·v) + x(1·v)`. -/
def half0 {k : ℕ} (x : (Fin (k + 1) → Bool) → ℝ) (v : Fin k → Bool) : ℝ :=
  x (Fin.cons false v) + x (Fin.cons true v)

/-- Second half `y₁ v = x(0·v) − x(1·v)`. -/
def half1 {k : ℕ} (x : (Fin (k + 1) → Bool) → ℝ) (v : Fin k → Bool) : ℝ :=
  x (Fin.cons false v) - x (Fin.cons true v)

/-- Fast Walsh–Hadamard transform: one butterfly level, then two transforms of half size. -/
def fwht : (k : ℕ) → ((Fin k → Bool) → ℝ) → ((Fin k → Bool) → ℝ)
  | 0, x => x
  | k + 1, x => fun u => if u 0 then fwht k (half1 x) (Fin.tail u) else fwht k (half0 x) (Fin.tail u)

/-- Additions and subtractions performed by `fwht`: one butterfly level (`2ᵏ⁺¹` operations)
plus two half-size transforms. -/
def fwhtAdds : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (k + 1) + 2 * fwhtAdds k

theorem walsh_cons {k : ℕ} (b c : Bool) (u v : Fin k → Bool) :
    walsh (Fin.cons b u : Fin (k + 1) → Bool) (Fin.cons c v) = s b c * walsh u v := by
  unfold walsh
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem sum_cons {k : ℕ} (f : (Fin (k + 1) → Bool) → ℝ) :
    ∑ v, f v = ∑ c : Bool, ∑ v : Fin k → Bool, f (Fin.cons c v) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem hadamard_succ {k : ℕ} (x : (Fin (k + 1) → Bool) → ℝ) (b : Bool) (u : Fin k → Bool) :
    hadamard x (Fin.cons b u) = hadamard (if b then half1 x else half0 x) u := by
  unfold hadamard
  rw [sum_cons]
  simp_rw [walsh_cons]
  rw [Fintype.sum_bool]
  cases b <;> simp [s, half0, half1, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add,
    mul_sub] <;> ring

/-- **[L] The fast transform equals the dense transform.** -/
theorem fwht_eq_hadamard : ∀ (k : ℕ) (x : (Fin k → Bool) → ℝ), fwht k x = hadamard x
  | 0, x => by
    funext u
    simp [fwht, hadamard, walsh]
    exact congrArg x (Subsingleton.elim _ _)
  | k + 1, x => by
    funext u
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    rw [hu, hadamard_succ]
    simp only [fwht, Fin.cons_zero, Fin.tail_cons]
    cases u 0 <;> simp [fwht_eq_hadamard k]

/-- **[L] Operation count**: `fwht` uses exactly `k · 2ᵏ` additions/subtractions. -/
theorem fwhtAdds_eq (k : ℕ) : fwhtAdds k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fwhtAdds, ih, pow_succ]; ring

/-- **[L]** For `k ≥ 2` the fast transform is strictly cheaper than the dense product with
`±1` entries, which needs `2ᵏ (2ᵏ − 1)` additions. -/
theorem fwht_lt_dense {k : ℕ} (hk : 2 ≤ k) : fwhtAdds k < 2 ^ k * (2 ^ k - 1) := by
  rw [fwhtAdds_eq]
  have hlt : k < 2 ^ k - 1 := by
    have h1 : k + 1 < 2 ^ k := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    omega
  calc k * 2 ^ k < (2 ^ k - 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = 2 ^ k * (2 ^ k - 1) := Nat.mul_comm _ _

/-! ## Incoherence -/

/-- **[L]** Every coordinate of the transform is bounded by the `ℓ¹` norm. -/
theorem abs_hadamard_le {k : ℕ} (x : (Fin k → Bool) → ℝ) (u : Fin k → Bool) :
    |hadamard x u| ≤ ∑ v, |x v| := by
  unfold hadamard
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_walsh, one_mul]

/-- **[L] A spike is spread perfectly**: `|(H e_w)_u| = 1` for every `u`. -/
theorem hadamard_spike {k : ℕ} (w u : Fin k → Bool) :
    |hadamard (fun v => if v = w then 1 else 0) u| = 1 := by
  unfold hadamard
  simp [abs_walsh]

end WalshHadamard
