import Espejo
import Mathlib.Tactic.FinCases

/-! T10. La traza y la traza del cuadrado en dimensiones 0, 1 y 2.
El argumento construye explícitamente una equivalencia invertible. -/
open Matrix
namespace BookMatrix

set_option maxHeartbeats 2000000

private theorem intertwine₂ (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (sa : Aᵀ = A) (sb : Bᵀ = B) (t : A.trace = B.trace)
    (q : (A*A).trace = (B*B).trace) :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Z.det ∧ A * Z = Z * B := by
  have a : A 1 0 = A 0 1 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 1) sa
  have b : B 1 0 = B 0 1 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 1) sb
  simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Matrix.mul_apply, a, b] at t q
  let u := A 0 0 - B 1 1
  let v := A 0 1 + B 0 1
  have p : (A 0 0 - B 0 0) * u + (A 0 1 - B 0 1) * v = 0 := by
    dsimp [u,v]
    linear_combination q/2 - (A 1 1 - A 0 0 + B 0 0 + B 1 1) * t / 2
  by_cases h : u^2 + v^2 = 0
  · have hu : A 0 0 = B 1 1 := sub_eq_zero.mp (show u = 0 by nlinarith [sq_nonneg v])
    have hv : A 0 1 = -B 0 1 := eq_neg_iff_add_eq_zero.mpr (show v = 0 by nlinarith [sq_nonneg u])
    refine ⟨!![0,-1;1,0], ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b] <;> linarith
  · refine ⟨!![u,v;v,-u], ?_, ?_⟩
    · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp only [of_apply, cons_val_zero, cons_val_one]
      intro hz
      exact h (by linarith)
    · have t' : A 1 1 = B 0 0 - u := by dsimp [u]; linarith
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, t', u, v] <;>
        dsimp [u,v] at p <;> linarith only [p]

theorem intertwine_small {k : ℕ} (hk : k ≤ 2) (A B : Matrix (Fin k) (Fin k) ℝ)
    (sa : Aᵀ = A) (sb : Bᵀ = B) (t : A.trace = B.trace)
    (q : (A*A).trace = (B*B).trace) :
    ∃ Z : Matrix (Fin k) (Fin k) ℝ, IsUnit Z.det ∧ A * Z = Z * B := by
  interval_cases k
  · exact ⟨1, by simp, by ext i; exact Fin.elim0 i⟩
  · refine ⟨1, by simp, ?_⟩
    rw [one_mul, mul_one]
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.trace] using t
  · exact intertwine₂ A B sa sb t q

end BookMatrix
#print axioms BookMatrix.intertwine_small
