import Mathlib

/-!
# The algebra of Walsh-diagonal codes: composition without dense matrices

Index set `𝔹ᵏ = Fin k → Bool`, `n = 2ᵏ`, Walsh–Hadamard transform `H` as in `WalshHadamard.lean`
(the definitions are repeated so the file stands alone). A **code** `c : 𝔹ᵏ → ℝ` (`n` numbers)
represents the operator `T_c x = 2⁻ᵏ H (c ⊙ H x)`, applied in `O(n log n)` additions and never
stored as an `n × n` matrix. Results, with their class:

* **[L] closed composition in code space**: `T_c ∘ T_d = T_{c⊙d}`, `T_c + T_d = T_{c+d}`,
  `T_𝟙 = id` (`op_comp`, `op_add`, `op_one`). Composing costs `n` products;
* **[L-known] Walsh characters are the eigenvectors**: `T_c χ_w = c(w) χ_w`
  (`op_character`);
* **[L] exact norm read from the code**: `‖T_c x‖² ≤ (max |c|)² ‖x‖²`, with equality on a
  character (`op_norm_sq_le`, `op_norm_attained`). This is the dyadic, exact counterpart of the
  Parseval bound for convolutional layers;
* **[L] bounded composition defect for quantized codes**:
  `‖(T_c T_d − T_{c'} T_{d'}) x‖² ≤ (A·δ_d + B·δ_c)² ‖x‖²` whenever `|c| ≤ A`, `|d'| ≤ B`,
  `|d − d'| ≤ δ_d`, `|c − c'| ≤ δ_c` entrywise (`comp_defect`);
* **[L-known] dyadic convolution**: `T_c x (u) = Σ_v h(u ⊕ v) x(v)` with `h = 2⁻ᵏ H c`
  (`op_eq_dyadic_conv`).
-/

namespace WalshCodeAlgebra

open Finset

/-- `s(a, b) = -1` if `a ∧ b`, else `1`. -/
def s (a b : Bool) : ℝ := if (a && b) then -1 else 1

/-- Walsh–Hadamard entry. -/
def walsh {k : ℕ} (u v : Fin k → Bool) : ℝ := ∏ i, s (u i) (v i)

/-- Walsh–Hadamard transform. -/
def hadamard {k : ℕ} (x : (Fin k → Bool) → ℝ) (u : Fin k → Bool) : ℝ := ∑ v, walsh u v * x v

theorem s_symm (a b : Bool) : s a b = s b a := by cases a <;> cases b <;> rfl

theorem walsh_symm {k : ℕ} (u v : Fin k → Bool) : walsh u v = walsh v u := by
  unfold walsh; exact Finset.prod_congr rfl fun i _ => s_symm _ _

theorem sum_s_mul_s (a a' : Bool) : ∑ b : Bool, s a b * s a' b = if a = a' then 2 else 0 := by
  cases a <;> cases a' <;> norm_num [s]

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

theorem hadamard_add {k : ℕ} (x y : (Fin k → Bool) → ℝ) :
    hadamard (x + y) = hadamard x + hadamard y := by
  funext u; simp [hadamard, mul_add, Finset.sum_add_distrib]

theorem hadamard_smul {k : ℕ} (a : ℝ) (x : (Fin k → Bool) → ℝ) :
    hadamard (a • x) = a • hadamard x := by
  funext u; simp [hadamard, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring

/-! ## The code algebra -/

/-- Walsh-diagonal operator with code `c`: `T_c x = 2⁻ᵏ H (c ⊙ H x)`. -/
noncomputable def op {k : ℕ} (c x : (Fin k → Bool) → ℝ) : (Fin k → Bool) → ℝ :=
  (2 ^ k : ℝ)⁻¹ • hadamard (fun w => c w * hadamard x w)

/-- `H (T_c x) = c ⊙ H x`. -/
theorem hadamard_op {k : ℕ} (c x : (Fin k → Bool) → ℝ) :
    hadamard (op c x) = fun w => c w * hadamard x w := by
  funext w
  rw [op, hadamard_smul, Pi.smul_apply, hadamard_hadamard, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- **[L] Closed composition**: `T_c (T_d x) = T_{c ⊙ d} x`. -/
theorem op_comp {k : ℕ} (c d x : (Fin k → Bool) → ℝ) :
    op c (op d x) = op (fun w => c w * d w) x := by
  unfold op
  congr 1
  funext u
  congr 1
  funext w
  rw [show hadamard ((2 ^ k : ℝ)⁻¹ • hadamard (fun w => d w * hadamard x w)) w =
      d w * hadamard x w from congrFun (hadamard_op d x) w]
  ring

/-- **[L]** `T_{c + d} = T_c + T_d`. -/
theorem op_add {k : ℕ} (c d x : (Fin k → Bool) → ℝ) : op (c + d) x = op c x + op d x := by
  unfold op
  rw [← smul_add, ← hadamard_add]
  congr 2
  funext w
  simp [add_mul]

/-- **[L]** `T_𝟙 = id`. -/
theorem op_one {k : ℕ} (x : (Fin k → Bool) → ℝ) : op (fun _ => 1) x = x := by
  funext u
  simp only [op, one_mul, Pi.smul_apply, smul_eq_mul]
  rw [show (fun w => hadamard x w) = hadamard x from rfl, hadamard_hadamard, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- Walsh character `χ_w (u) = H u w`. -/
def character {k : ℕ} (w : Fin k → Bool) : (Fin k → Bool) → ℝ := fun u => walsh u w

/-- **[L-known] Characters are eigenvectors**: `T_c χ_w = c(w) χ_w`. -/
theorem op_character {k : ℕ} (c : (Fin k → Bool) → ℝ) (w : Fin k → Bool) :
    op c (character w) = c w • character w := by
  have hH : hadamard (character w) = fun v => if v = w then (2 : ℝ) ^ k else 0 := by
    funext v
    simp only [hadamard, character]
    rw [show (fun u => walsh v u * walsh u w) = fun u => walsh v u * walsh w u from
      funext fun u => by rw [walsh_symm u w]]
    exact walsh_orth v w
  funext u
  have e1 : (fun w' => c w' * hadamard (character w) w') =
      fun w' => if w' = w then c w * (2 : ℝ) ^ k else 0 := by
    funext w'
    rw [hH]
    by_cases h : w' = w
    · subst h; simp
    · simp [h]
  have e2 : hadamard (fun w' => if w' = w then c w * (2 : ℝ) ^ k else 0) u =
      walsh u w * (c w * 2 ^ k) := by
    unfold hadamard
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [op, Pi.smul_apply, e1, e2, smul_eq_mul, Pi.smul_apply, smul_eq_mul, character]
  calc (2 ^ k : ℝ)⁻¹ * (walsh u w * (c w * 2 ^ k)) = c w * walsh u w * ((2 ^ k : ℝ)⁻¹ * 2 ^ k) := by
        ring
    _ = c w * walsh u w := by rw [inv_mul_cancel₀ (by positivity), mul_one]

theorem sum_sq_op {k : ℕ} (c x : (Fin k → Bool) → ℝ) :
    ∑ u, op c x u ^ 2 = (2 ^ k : ℝ)⁻¹ * ∑ w, (c w * hadamard x w) ^ 2 := by
  have hp := parseval (op c x)
  rw [hadamard_op] at hp
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [show ∑ w, (c w * hadamard x w) ^ 2 = 2 ^ k * ∑ u, op c x u ^ 2 from hp, ← mul_assoc,
    inv_mul_cancel₀ h2, one_mul]

/-- **[L] Exact norm from the code**: `‖T_c x‖² ≤ C² ‖x‖²` whenever `|c| ≤ C`. -/
theorem op_norm_sq_le {k : ℕ} (c x : (Fin k → Bool) → ℝ) {C : ℝ} (hc : ∀ w, |c w| ≤ C) :
    ∑ u, op c x u ^ 2 ≤ C ^ 2 * ∑ u, x u ^ 2 := by
  rw [sum_sq_op]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hb : ∑ w, (c w * hadamard x w) ^ 2 ≤ C ^ 2 * ∑ w, hadamard x w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_pow]
    have : c w ^ 2 ≤ C ^ 2 := by
      have h0 := abs_nonneg (c w)
      nlinarith [hc w, sq_abs (c w)]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [parseval] at hb
  calc (2 ^ k : ℝ)⁻¹ * ∑ w, (c w * hadamard x w) ^ 2
      ≤ (2 ^ k : ℝ)⁻¹ * (C ^ 2 * (2 ^ k * ∑ v, x v ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C ^ 2 * ∑ u, x u ^ 2 := by field_simp

/-- **[L] … attained** on the character of a coordinate where `|c|` is maximal. -/
theorem op_norm_attained {k : ℕ} (c : (Fin k → Bool) → ℝ) (w : Fin k → Bool) :
    ∑ u, op c (character w) u ^ 2 = c w ^ 2 * ∑ u, character w u ^ 2 := by
  rw [op_character]
  simp [Pi.smul_apply, mul_pow, Finset.mul_sum]

/-- **[L] Bounded composition defect for quantized codes.** -/
theorem comp_defect {k : ℕ} (c d c' d' x : (Fin k → Bool) → ℝ) {A B δc δd : ℝ}
    (hA : ∀ w, |c w| ≤ A) (hB : ∀ w, |d' w| ≤ B) (hδc : ∀ w, |c w - c' w| ≤ δc)
    (hδd : ∀ w, |d w - d' w| ≤ δd) :
    ∑ u, (op c (op d x) u - op c' (op d' x) u) ^ 2 ≤ (A * δd + B * δc) ^ 2 * ∑ u, x u ^ 2 := by
  have hlin : ∀ u, op c (op d x) u - op c' (op d' x) u =
      op (fun w => c w * d w - c' w * d' w) x u := by
    intro u
    rw [op_comp, op_comp]
    have := congrFun (op_add (fun w => c w * d w - c' w * d' w) (fun w => c' w * d' w) x) u
    simp only [Pi.add_apply] at this
    rw [show (fun w => c w * d w - c' w * d' w) + (fun w => c' w * d' w) =
        fun w => c w * d w by funext w; simp] at this
    rw [this]
    ring
  simp_rw [hlin]
  refine op_norm_sq_le _ x fun w => ?_
  have e : c w * d w - c' w * d' w = c w * (d w - d' w) + d' w * (c w - c' w) := by ring
  rw [e]
  calc |c w * (d w - d' w) + d' w * (c w - c' w)|
      ≤ |c w| * |d w - d' w| + |d' w| * |c w - c' w| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * δd + B * δc := by
        have h1 := abs_nonneg (c w); have h2 := abs_nonneg (d w - d' w)
        have h3 := abs_nonneg (d' w); have h4 := abs_nonneg (c w - c' w)
        nlinarith [hA w, hB w, hδc w, hδd w]

/-! ## Dyadic convolution -/

theorem s_xor (a a' b : Bool) : s a b * s a' b = s (xor a a') b := by
  cases a <;> cases a' <;> cases b <;> norm_num [s]

theorem walsh_xor {k : ℕ} (u v w : Fin k → Bool) :
    walsh u w * walsh v w = walsh (fun i => xor (u i) (v i)) w := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => s_xor _ _ _

/-- **[L-known] Dyadic convolution theorem**: `T_c x (u) = Σ_v h(u ⊕ v) x(v)`, `h = 2⁻ᵏ H c`. -/
theorem op_eq_dyadic_conv {k : ℕ} (c x : (Fin k → Bool) → ℝ) (u : Fin k → Bool) :
    op c x u = ∑ v, (2 ^ k : ℝ)⁻¹ * hadamard c (fun i => xor (u i) (v i)) * x v := by
  simp only [op, Pi.smul_apply, smul_eq_mul, hadamard, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← walsh_xor u v w, walsh_symm w v]
  ring

end WalshCodeAlgebra
