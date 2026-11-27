import Mathlib

/-!
# Paley's first construction: Hadamard matrices of order `q + 1` for `q ≡ 3 (mod 4)`

Let `F` be a finite field with `q = |F| ≡ 3 (mod 4)` and `χ` its quadratic character. The
Jacobsthal matrix is `Q a b = χ(a − b)`. On `Option F` (`none` is a point at infinity) the skew
core is `S = [[0, 1ᵀ], [−1, Q]]`, and Paley's matrix is `H = I + S`. Every claim is labelled:

* **[L] the character sum**: `Σ_c χ(c) χ(c + d) = −1` for `d ≠ 0` (`sum_chi_mul_chi_add`);
* **[L] Jacobsthal identities**: `Qᵀ = −Q` (because `χ(−1) = −1`), zero row sums, and
  `Q Qᵀ = q I − J` (`jacobsthal_transpose`, `sum_chi_sub`, `jacobsthal_mul_transpose`);
* **[L] the core is skew with `S Sᵀ = q I`** (`core_transpose`, `core_mul_transpose`);
* **[L] Paley I**: `H` has entries `±1` and `H Hᵀ = (q + 1) I`, i.e. `H` is a Hadamard matrix of
  order `q + 1` (`paley_hadamard`);
* **[L] a Hadamard matrix of order 12**, an order that is not a power of two
  (`hadamard_order_twelve`).
-/

namespace PaleyHadamard

open Matrix Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem ringChar_ne_two (h3 : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_iff_char_two.1 h
  omega

theorem chi_neg_one (h3 : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two h3), ZMod.χ₄_nat_three_mod_four h3]

theorem chi_mul_self {a : F} (ha : a ≠ 0) : quadraticChar F a * quadraticChar F a = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one ha

theorem chi_neg (h3 : Fintype.card F % 4 = 3) (a : F) :
    quadraticChar F (-a) = -quadraticChar F a := by
  rw [show -a = (-1) * a by ring, map_mul, chi_neg_one h3, neg_one_mul]

/-- **[L]** Row sums of the Jacobsthal matrix vanish: `Σ_c χ(a − c) = 0`. -/
theorem sum_chi_sub (h3 : Fintype.card F % 4 = 3) (a : F) :
    ∑ c : F, quadraticChar F (a - c) = 0 := by
  rw [← quadraticChar_sum_zero (ringChar_ne_two h3)]
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun c => rfl

/-- **[L] The character sum**: `Σ_c χ(c) χ(c + d) = −1` for `d ≠ 0`. -/
theorem sum_chi_mul_chi_add (h3 : Fintype.card F % 4 = 3) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have hstep1 : ∑ c : F, quadraticChar F c * quadraticChar F (c + d) =
      ∑ c ∈ univ.erase 0, quadraticChar F (1 + d * c⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    have h : c + d = c * (1 + d * c⁻¹) := by field_simp
    rw [h, map_mul, ← mul_assoc, chi_mul_self hc0, one_mul]
  have hstep2 : ∑ c ∈ univ.erase (0 : F), quadraticChar F (1 + d * c⁻¹) =
      ∑ y ∈ univ.erase (1 : F), quadraticChar F y := by
    refine Finset.sum_nbij' (fun c => 1 + d * c⁻¹) (fun y => d * (y - 1)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro h
      have h' : d * c⁻¹ = 0 := by linear_combination h
      exact mul_ne_zero hd (inv_ne_zero hc0) h'
    · intro y hy
      have hy1 : y ≠ 1 := Finset.ne_of_mem_erase hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      exact mul_ne_zero hd (inv_ne_zero (sub_ne_zero.2 hy1))
    · intro c hc
      have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
      rw [show 1 + d * c⁻¹ - 1 = d * c⁻¹ by ring]
      field_simp
    · intro y hy
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hy)
      field_simp
      ring
    · intro c _
      rfl
  rw [hstep1, hstep2, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    quadraticChar_sum_zero (ringChar_ne_two h3), map_one]
  ring

/-- Jacobsthal matrix `Q a b = χ(a − b)`. -/
def jacobsthal : Matrix F F ℤ := Matrix.of fun a b => quadraticChar F (a - b)

/-- **[L]** `Qᵀ = −Q`. -/
theorem jacobsthal_transpose (h3 : Fintype.card F % 4 = 3) :
    (jacobsthal : Matrix F F ℤ)ᵀ = -jacobsthal := by
  ext a b
  simp only [jacobsthal, transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  rw [← neg_sub, chi_neg h3]

/-- **[L]** Inner products of the rows: `Σ_c χ(a − c) χ(b − c) = q − 1` if `a = b`, else `−1`. -/
theorem sum_chi_sub_mul (h3 : Fintype.card F % 4 = 3) (a b : F) :
    ∑ c : F, quadraticChar F (a - c) * quadraticChar F (b - c) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  have hsub : ∑ c : F, quadraticChar F (a - c) * quadraticChar F (b - c) =
      ∑ x : F, quadraticChar F x * quadraticChar F (x + (a - b)) := by
    refine Fintype.sum_equiv (Equiv.subLeft b) _ _ fun c => ?_
    show quadraticChar F (a - c) * quadraticChar F (b - c) =
      quadraticChar F (b - c) * quadraticChar F (b - c + (a - b))
    rw [show b - c + (a - b) = a - c by ring, mul_comm]
  rw [hsub]
  split_ifs with hab
  · subst hab
    simp only [sub_self, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul,
      zero_add, Finset.sum_congr rfl fun x hx => chi_mul_self (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [Nat.cast_sub h1]
    ring
  · exact sum_chi_mul_chi_add h3 (sub_ne_zero.2 hab)

/-- **[L]** `Q Qᵀ = q I − J`. -/
theorem jacobsthal_mul_transpose (h3 : Fintype.card F % 4 = 3) (a b : F) :
    ((jacobsthal : Matrix F F ℤ) * (jacobsthal : Matrix F F ℤ)ᵀ) a b =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  rw [Matrix.mul_apply]
  exact sum_chi_sub_mul h3 a b

/-- Skew core `S = [[0, 1ᵀ], [−1, Q]]` on `Option F`. -/
def core : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some a, some b => quadraticChar F (a - b)

/-- **[L]** `Sᵀ = −S`. -/
theorem core_transpose (h3 : Fintype.card F % 4 = 3) :
    (core : Matrix (Option F) (Option F) ℤ)ᵀ = -core := by
  ext x y
  rw [transpose_apply, Matrix.neg_apply]
  cases x with
  | none =>
    cases y with
    | none => show (0 : ℤ) = -0; rfl
    | some b => show (-1 : ℤ) = -1; rfl
  | some a =>
    cases y with
    | none => show (1 : ℤ) = -(-1); rfl
    | some b =>
      show quadraticChar F (b - a) = -quadraticChar F (a - b)
      rw [← neg_sub, chi_neg h3]

/-- **[L]** `S Sᵀ = q I`. -/
theorem core_mul_transpose (h3 : Fintype.card F % 4 = 3) :
    (core : Matrix (Option F) (Option F) ℤ) * coreᵀ = (Fintype.card F : ℤ) • 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply]
  cases x with
  | none =>
    cases y with
    | none =>
      show (0 : ℤ) * 0 + ∑ _c : F, (1 : ℤ) * 1 =
        (Fintype.card F : ℤ) • (if (none : Option F) = none then (1 : ℤ) else 0)
      simp
    | some b =>
      show (0 : ℤ) * (-1) + ∑ c : F, (1 : ℤ) * quadraticChar F (b - c) =
        (Fintype.card F : ℤ) • (if (none : Option F) = some b then (1 : ℤ) else 0)
      rw [if_neg (by simp), smul_zero, zero_mul, zero_add]
      simp only [one_mul]
      exact sum_chi_sub h3 b
  | some a =>
    cases y with
    | none =>
      show (-1 : ℤ) * 0 + ∑ c : F, quadraticChar F (a - c) * 1 =
        (Fintype.card F : ℤ) • (if (some a : Option F) = none then (1 : ℤ) else 0)
      rw [if_neg (by simp), smul_zero, mul_zero, zero_add]
      simp only [mul_one]
      exact sum_chi_sub h3 a
    | some b =>
      show (-1 : ℤ) * (-1) + ∑ c : F, quadraticChar F (a - c) * quadraticChar F (b - c) =
        (Fintype.card F : ℤ) • (if (some a : Option F) = some b then (1 : ℤ) else 0)
      rw [sum_chi_sub_mul h3 a b]
      by_cases hab : a = b
      · rw [if_pos hab, if_pos (congrArg some hab), smul_eq_mul]
        ring
      · rw [if_neg hab, if_neg (fun h => hab (Option.some_injective _ h)), smul_zero]
        ring

/-- Paley's matrix `H = I + S`. -/
def paley : Matrix (Option F) (Option F) ℤ := 1 + core

/-- **[L] Paley I**: `H` has entries `±1` and `H Hᵀ = (q + 1) I`. -/
theorem paley_hadamard (h3 : Fintype.card F % 4 = 3) :
    (∀ x y, (paley : Matrix (Option F) (Option F) ℤ) x y = 1 ∨ paley x y = -1) ∧
      (paley : Matrix (Option F) (Option F) ℤ) * paleyᵀ =
        (Fintype.card (Option F) : ℤ) • 1 := by
  constructor
  · intro x y
    cases x with
    | none =>
      cases y with
      | none => left; simp [paley, core]
      | some b => left; simp [paley, core]
    | some a =>
      cases y with
      | none => right; simp [paley, core]
      | some b =>
        by_cases hab : a = b
        · subst hab
          left
          simp [paley, core]
        · simp only [paley, core, Matrix.add_apply, Matrix.one_apply, Option.some.injEq, hab,
            if_false, zero_add]
          exact quadraticChar_dichotomy (sub_ne_zero.2 hab)
  · have hT := core_transpose h3
    have hM := core_mul_transpose h3
    simp only [paley, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hM]
    rw [hT, Fintype.card_option]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- **[L]** A Hadamard matrix of order 12 (not a power of two), from `F = ZMod 11`. -/
theorem hadamard_order_twelve :
    ∃ H : Matrix (Option (ZMod 11)) (Option (ZMod 11)) ℤ,
      (∀ x y, H x y = 1 ∨ H x y = -1) ∧ H * Hᵀ = (12 : ℤ) • 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h3 : Fintype.card (ZMod 11) % 4 = 3 := by rw [ZMod.card]
  obtain ⟨h1, h2⟩ := paley_hadamard h3
  refine ⟨paley, h1, ?_⟩
  rw [h2, Fintype.card_option, ZMod.card]
  norm_num

end PaleyHadamard
