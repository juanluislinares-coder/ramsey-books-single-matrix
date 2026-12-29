import Espejo
import Clasificacion
import Mathlib.Data.Fintype.Sum

/-! # The energy formula and the two principal blocks of the deficit Laplacian -/
open Finset Matrix
namespace BookMatrix
variable {V m : Type} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]

def weightedL (a b : ℕ) (r : V → V → Bool) (i j : V) : ℤ :=
  (if i = j then ∑ k, u a b r i k else 0) - u a b r i j

/-- Theorem 8, with ordered pairs instead of i < j. -/
theorem energy_all (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (x : V → ℝ) :
    let e := (b:ℤ) - a
    let c := (Fintype.card V:ℤ) - 2 * ((a:ℤ) + b)
    2 * ∑ k, app e r x k ^ 2 =
      2 * ∑ i, ((∑ j, Q e r i j : ℤ) : ℝ) * x i ^ 2 +
        ∑ i, ∑ j, (↑(c + 4 * u a b r i j) : ℝ) * (x i - x j) ^ 2 := by
  intro e c
  rw [spring_general e r hr, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp
  · unfold Q e c
    rw [gram a b r hr i j h, u, if_neg h]
    push_cast
    ring

/-- Equation (25), including the diagonal, with the actual Laplacian. -/
theorem lap_square (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (size : Fintype.card V = 2 * (a+b)) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = -1)
    (row : ∀ i, ∑ j, T ((b:ℤ) - a) r i j = ρ) (i j : V) :
    Q ((b:ℤ) - a) r i j = (if i = j then 1 else 0) + 4 * weightedL a b r i j := by
  let e := (b:ℤ) - a
  have off (l : V) (h : i ≠ l) : Q e r i l = -4 * u a b r i l := by
    unfold Q e
    rw [gram a b r hr i l h, u, if_neg h, size]
    push_cast; ring
  by_cases h : i = j
  · subst j
    have one : ∑ l, Q e r i l = 1 := by
      unfold Q e; rw [sum_comm]
      simp only [← mul_sum, row, ← sum_mul]
      rcases hρ with hρ | hρ <;> subst ρ <;> norm_num
    have mass : (∑ l, Q e r i l) + 4 * ∑ l, u a b r i l = Q e r i i := by
      rw [mul_sum, ← sum_add_distrib, sum_eq_single i]
      · simp [u]
      · intro l _ hl; rw [off l (Ne.symm hl)]; ring
      · simp
    rw [one] at mass
    rw [weightedL, if_pos rfl, if_pos rfl, show u a b r i i = 0 by simp [u], sub_zero]
    exact mass.symm
  · rw [weightedL, if_neg h, if_neg h, off j h]; ring

def blockT (e : ℤ) (r : V → V → Bool) (f g : m → V) : Matrix m m ℝ :=
  Matrix.of fun i j => (T e r (f i) (g j) : ℝ)

def blockL (a b : ℕ) (r : V → V → Bool) (f : m → V) : Matrix m m ℝ :=
  Matrix.of fun i j => (weightedL a b r (f i) (f j) : ℝ)

def LeftPart (E : (m ⊕ m) ≃ V) (i : m) := E (.inl i)
def RightPart (E : (m ⊕ m) ≃ V) (i : m) := E (.inr i)

omit [DecidableEq m] in
theorem split_gram (e : ℤ) (r : V → V → Bool) (E : (m ⊕ m) ≃ V)
    (f g : m → V) (i j : m) :
    ((blockT e r f (LeftPart E) * blockT e r (LeftPart E) g +
      blockT e r f (RightPart E) * blockT e r (RightPart E) g) i j) =
      (Q e r (f i) (g j) : ℝ) := by
  rw [Q, ← Equiv.sum_comp E, Fintype.sum_sum_type]
  simp [blockT, LeftPart, RightPart, Matrix.mul_apply]

theorem matrix_blocks (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = -1)
    (row : ∀ i, ∑ j, T ((b:ℤ) - a) r i j = ρ)
    (E : (m ⊕ m) ≃ V) (hm : Fintype.card m = a+b)
    (closed : ∀ i j, u a b r (LeftPart E i) (RightPart E j) = 0) :
    let e := (b:ℤ) - a
    let P := blockT e r (LeftPart E) (LeftPart E)
    let X := blockT e r (LeftPart E) (RightPart E)
    let R := blockT e r (RightPart E) (RightPart E)
    P * X + X * R = 0 ∧
    P * P + X * Xᵀ = 1 + (4:ℝ) • blockL a b r (LeftPart E) ∧
    Xᵀ * X + R * R = 1 + (4:ℝ) • blockL a b r (RightPart E) := by
  intro e P X R
  have size : Fintype.card V = 2*(a+b) := by
    rw [← Fintype.card_congr E, Fintype.card_sum, hm]; omega
  have flip : Xᵀ = blockT e r (RightPart E) (LeftPart E) := by
    ext i j
    exact congrArg Int.cast (T_symm e hr _ _)
  have aux := lap_square a b r hr size ρ hρ row
  rw [flip]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have ne : LeftPart E i ≠ RightPart E j := by simp [LeftPart, RightPart]
    unfold P X R e
    rw [split_gram, aux, weightedL, if_neg ne, if_neg ne, closed]
    simp
  · ext i j
    unfold P X e
    rw [split_gram, aux]
    simp [blockL, Matrix.one_apply, LeftPart]
  · ext i j
    unfold R X e
    rw [split_gram, aux]
    simp [blockL, Matrix.one_apply, RightPart]

#print axioms energy_all
#print axioms lap_square
#print axioms matrix_blocks
end BookMatrix
