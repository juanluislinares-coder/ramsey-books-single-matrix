import Resortes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Matrix

/-! # The mirror law
When the map of missing pages breaks into two halves, `T = [[P, Q], [Qᵀ, R]]` and the off-diagonal block of `T²` is zero.
If `Q` is invertible the two halves are mirror images: `R = -Q⁻¹PQ`, and both half maps have the same characteristic polynomial. -/
namespace BookMatrix
variable {m : Type} [Fintype m] [DecidableEq m]

theorem mirror (P Q R L₁ L₂ : Matrix m m ℝ) (hQ : IsUnit Q.det) (off : P * Q + Q * R = 0)
    (h1 : P * P + Q * Qᵀ = 1 + (4:ℝ) • L₁) (h2 : Qᵀ * Q + R * R = 1 + (4:ℝ) • L₂) :
    R = -(Q⁻¹ * P * Q) ∧ L₂ = Q⁻¹ * L₁ * Q ∧ L₂.charpoly = L₁.charpoly ∧ (-R).charpoly = P.charpoly := by
  have i1 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hQ
  have i2 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hQ
  have eR : Q * R = -(P * Q) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact off
  have R1 : R = -(Q⁻¹ * P * Q) := by
    calc R = Q⁻¹ * (Q * R) := by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
      _ = -(Q⁻¹ * P * Q) := by rw [eR, Matrix.mul_neg, Matrix.mul_assoc]
  have nn : ∀ A : Matrix m m ℝ, - -A = A := fun A => by ext i j; simp
  have sq : Q * (R * R) = P * P * Q := by
    rw [← Matrix.mul_assoc, eR, Matrix.neg_mul, Matrix.mul_assoc, eR, Matrix.mul_neg, Matrix.mul_assoc P P Q]
    exact nn _
  have key : Q * (1 + (4:ℝ) • L₂) = (1 + (4:ℝ) • L₁) * Q := by
    rw [← h1, ← h2, Matrix.mul_add, Matrix.add_mul, sq, Matrix.mul_assoc Q Qᵀ Q, add_comm]
  have k2 : Q * L₂ = L₁ * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul] at key
    exact smul_right_injective _ (by norm_num : (4:ℝ) ≠ 0) (add_left_cancel key)
  have L : L₂ = Q⁻¹ * L₁ * Q := by
    rw [Matrix.mul_assoc, ← k2, ← Matrix.mul_assoc, i1, Matrix.one_mul]
  have cp : ∀ A : Matrix m m ℝ, (Q⁻¹ * A * Q).charpoly = A.charpoly := by
    intro A
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, i2, Matrix.one_mul]
  have nR : -R = Q⁻¹ * P * Q := by rw [R1]; exact nn _
  exact ⟨R1, L, by rw [L, cp], by rw [nR, cp]⟩

end BookMatrix

#print axioms BookMatrix.mirror
