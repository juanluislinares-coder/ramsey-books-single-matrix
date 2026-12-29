import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Bases ortonormales de los núcleos de las matrices de cruce. -/
open Matrix Module WithLp

set_option maxHeartbeats 900000
namespace BookMatrix

variable {m : Type} [Fintype m] [DecidableEq m]

theorem ker_frame (Q : Matrix m m ℝ) (k : ℕ) (hk : Q.rank + k = Fintype.card m) :
    ∃ X : Matrix m (Fin k) ℝ, Xᵀ * X = 1 ∧ Q * X = 0 ∧
      ∀ v, Q *ᵥ v = 0 → (X * Xᵀ) *ᵥ v = v := by
  let K := LinearMap.ker Q.toEuclideanLin
  have hdim : finrank ℝ K = k := by
    have hh := LinearMap.finrank_range_add_finrank_ker Q.toEuclideanLin
    have hr : Q.rank = finrank ℝ (LinearMap.range Q.toEuclideanLin) :=
      Q.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℝ m) (PiLp.basisFun 2 ℝ m)
    rw [← hr, finrank_euclideanSpace, ← hk] at hh
    exact Nat.add_left_cancel hh
  let B := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim)
  let X : Matrix m (Fin k) ℝ := Matrix.of (fun i j => (B j).val i)
  have inner_eq (u v : K) :
      inner ℝ u v = (ofLp u.val) ⬝ᵥ (ofLp v.val) := by
    change ofLp v.val ⬝ᵥ star (ofLp u.val) = _
    simp only [star_trivial, dotProduct_comm (ofLp v.val)]
  refine ⟨X, ?_, ?_, ?_⟩
  · ext i j
    change ofLp (B i).val ⬝ᵥ ofLp (B j).val = _
    rw [← inner_eq, B.inner_eq_ite, Matrix.one_apply]
  · ext i j
    have hh : Q.toEuclideanLin (B j).val = 0 := (B j).property
    exact congrArg (fun v : EuclideanSpace ℝ m => v i) hh
  · intro v hv
    let y : K := ⟨toLp 2 v, show Q.toEuclideanLin (toLp 2 v) = 0 from congrArg (toLp 2) hv⟩
    rw [← mulVec_mulVec]
    funext i
    have hi := congrArg (fun x : K => x.val i) (B.sum_repr' y)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, inner_eq] at hi
    change ∑ j, (B j).val i * (ofLp (B j).val ⬝ᵥ v) = v i
    simp_rw [mul_comm ((B _).val i)]
    exact hi

end BookMatrix
#print axioms BookMatrix.ker_frame
