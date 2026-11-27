import WalshCodeAlgebra

/-! Exact observational equivalence for partial spectral readouts. -/
namespace PartialSpectrum
open WalshCodeAlgebra

variable {k : ℕ}
abbrev Index (k : ℕ) := Fin k → Bool

def agrees (S : Set (Index k)) (c d : Index k → ℝ) : Prop :=
  ∀ x : Index k → ℝ, ∀ i ∈ S, hadamard (op c x) i = hadamard (op d x) i

theorem agrees_iff (S : Set (Index k)) (c d : Index k → ℝ) :
    agrees S c d ↔ ∀ i ∈ S, c i = d i := by
  constructor
  · intro h i hi
    have e := h (hadamard (fun _ => 1)) i hi
    simp only [hadamard_op,hadamard_hadamard,mul_one] at e
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)) e
  · intro h x i hi
    simp only [hadamard_op,h i hi]

theorem compose_agrees (S : Set (Index k)) {a b c d : Index k → ℝ}
    (h : agrees S a b) (g : agrees S c d) :
    agrees S (fun i => a i*c i) (fun i => b i*d i) := by
  apply (agrees_iff ..).mpr
  intro i hi
  rw [(agrees_iff ..).mp h i hi,(agrees_iff ..).mp g i hi]

theorem omitted_frequency (S : Set (Index k)) (w : Index k) (hw : w ∉ S) :
    agrees S (fun i => if i=w then 1 else 0) (fun _ => 0) ∧
    ¬ agrees (Set.insert w S) (fun i => if i=w then 1 else 0) (fun _ => 0) := by
  constructor
  · apply (agrees_iff ..).mpr
    intro i hi
    have hne : i ≠ w := by
      rintro rfl
      exact hw hi
    simp [hne]
  · intro bad
    have e := (agrees_iff ..).mp bad w (Set.mem_insert _ _)
    simp at e

end PartialSpectrum
