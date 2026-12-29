import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.Module

/-! El espacio fijo del cuadrado y las multiplicidades algebraicas de ±1. -/
namespace BookMatrix
open Matrix Module Module.End
set_option maxHeartbeats 1500000

private theorem fixed_sq {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : Module.End ℝ E) :
    finrank ℝ (eigenspace (F ^ 2) 1) =
      finrank ℝ (eigenspace F 1) + finrank ℝ (eigenspace F (-1)) := by
  have inf_zero : eigenspace F 1 ⊓ eigenspace F (-1) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v h
    rcases Submodule.mem_inf.mp h with ⟨h₁,h₂⟩
    rw [mem_eigenspace_iff, one_smul] at h₁
    rw [mem_eigenspace_iff, neg_smul, one_smul, h₁] at h₂
    have h : (2:ℝ) • v = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h₂
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have sup_eq : eigenspace (F ^ 2) 1 = eigenspace F 1 ⊔ eigenspace F (-1) := by
    ext v
    rw [mem_eigenspace_iff, one_smul, pow_two, Module.End.mul_apply, Submodule.mem_sup]
    constructor
    · intro h
      refine ⟨(2:ℝ)⁻¹ • (v + F v), ?_, (2:ℝ)⁻¹ • (v - F v), ?_, ?_⟩
      · rw [mem_eigenspace_iff, one_smul, map_smul, map_add, h, add_comm]
      · rw [mem_eigenspace_iff, neg_smul, one_smul, map_smul, map_sub, h, ← smul_neg,
          neg_sub]
      · module
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [mem_eigenspace_iff, one_smul] at hx
      rw [mem_eigenspace_iff, neg_smul, one_smul] at hy
      rw [map_add, hx, hy, map_add, hx, map_neg, hy, neg_neg]
  rw [sup_eq, ← Submodule.finrank_sup_add_finrank_inf_eq, inf_zero, finrank_bot, add_zero]

/-- Para una matriz simétrica real, las dos multiplicidades de raíces
se obtienen de un único espacio vectorial. -/
theorem roots_of_square {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ)
    (h : Aᵀ = A) :
    A.charpoly.rootMultiplicity 1 + A.charpoly.rootMultiplicity (-1) =
      finrank ℝ (eigenspace (A.toEuclideanLin ^ 2) 1) := by
  have hh : A.IsHermitian := by
    change Aᴴ = A
    exact (show Aᴴ = Aᵀ by ext i j; simp) |>.trans h
  have hs := (Matrix.isHermitian_iff_isSymmetric.mp hh).isFinitelySemisimple
  have cp : A.toEuclideanLin.charpoly = A.charpoly :=
    A.charpoly_toLin (PiLp.basisFun 2 ℝ m)
  rw [fixed_sq, ← hs.maxGenEigenspace_eq_eigenspace,
    ← hs.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq,
    LinearMap.finrank_maxGenEigenspace_eq, cp]

end BookMatrix
#print axioms BookMatrix.roots_of_square
