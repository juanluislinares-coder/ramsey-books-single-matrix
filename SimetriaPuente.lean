import Espejo

/-! T10. Prolongación de una matriz entre los dos núcleos y comparación
de trazas. Las identidades no requieren que el cruce sea invertible. -/

namespace BookMatrix
open Matrix
set_option maxHeartbeats 1200000

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Si X e Y son las bases ortonormales de los núcleos de Qᵀ y Q,
cualquier equivalencia Z entre sus coordenadas completa Q a una biyección. -/
theorem extension_unit (Q : Matrix m m ℝ) (X Y : Matrix m n ℝ)
    (Z : Matrix n n ℝ) (xx : Xᵀ * X = 1) (xq : Xᵀ * Q = 0)
    (cover : ∀ v, Q *ᵥ v = 0 → (Y * Yᵀ) *ᵥ v = v) (hz : IsUnit Z.det) :
    IsUnit (Q + X * Z * Yᵀ).det := by
  rw [isUnit_iff_ne_zero]
  intro hz'
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
  have h0 := congrArg (fun w => Xᵀ *ᵥ w) h
  have xx' : Xᵀ * (Q + X * Z * Yᵀ) = Z * Yᵀ := by
    rw [Matrix.mul_add, xq, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, xx,
      Matrix.one_mul]
  change Xᵀ *ᵥ ((Q + X * Z * Yᵀ) *ᵥ v) = Xᵀ *ᵥ 0 at h0
  rw [mulVec_mulVec, xx', ← mulVec_mulVec, mulVec_zero] at h0
  have hy : Yᵀ *ᵥ v = 0 := by
    by_contra bad
    exact (isUnit_iff_ne_zero.mp hz) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,bad,h0⟩)
  rw [add_mulVec, ← mulVec_mulVec, hy, mulVec_zero, add_zero] at h
  have h1 := cover v h
  rw [← mulVec_mulVec, hy, mulVec_zero] at h1
  exact hv h1.symm

omit [DecidableEq m] [DecidableEq n] in
/-- Estabilidad de un núcleo e identidad para la matriz de la restricción. -/
theorem frame_restrict (P Q B : Matrix m m ℝ) (X : Matrix m n ℝ)
    (h : Q * P = B * Q) (qx : Q * X = 0)
    (cover : ∀ v, Q *ᵥ v = 0 → (X * Xᵀ) *ᵥ v = v) :
    P * X = X * (Xᵀ * P * X) := by
  have h0 : Q * (P * X) = 0 := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, qx, Matrix.mul_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  have hn : Q *ᵥ (fun l => (P*X) l j) = 0 := by
    funext l
    exact congrArg (fun C : Matrix m n ℝ => C l j) h0
  exact congrFun (cover _ hn).symm i

omit [DecidableEq m] [DecidableEq n] in
/-- Una equivalencia entre restricciones se extiende a todo el espacio. -/
theorem extend_intertwining (P Q B : Matrix m m ℝ) (X Y : Matrix m n ℝ)
    (A C Z : Matrix n n ℝ) (cross : P * Q = Q * B)
    (left : P * X = X * A) (right : Yᵀ * B = C * Yᵀ) (link : A * Z = Z * C) :
    P * (Q + X * Z * Yᵀ) = (Q + X * Z * Yᵀ) * B := by
  rw [Matrix.mul_add, Matrix.add_mul, cross, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, left, Matrix.mul_assoc X A, link, ← Matrix.mul_assoc X Z,
    Matrix.mul_assoc (X*Z) C, ← right, Matrix.mul_assoc (X*Z) Yᵀ]

/-- La traza que no se cancela al comparar los bloques es exactamente
la diferencia de trazas de sus restricciones. También se aplica a potencias. -/
theorem trace_difference (P Q B : Matrix m m ℝ) (X Y : Matrix m n ℝ)
    (A C : Matrix n n ℝ) (cross : P * Q = Q * B)
    (left : P * X = X * A) (right : Yᵀ * B = C * Yᵀ)
    (yy : Yᵀ * Y = 1) (qy : Q * Y = 0) (hu : IsUnit (Q + X * Yᵀ).det) :
    P.trace - B.trace = A.trace - C.trace := by
  let W := Q + X * Yᵀ
  have u : W⁻¹ * W = 1 := nonsing_inv_mul W hu
  have v : W * W⁻¹ = 1 := mul_nonsing_inv W hu
  have wy : W * Y = X := by
    unfold W
    rw [Matrix.add_mul, qy, zero_add, Matrix.mul_assoc, yy, Matrix.mul_one]
  have ix : W⁻¹ * X = Y := by
    rw [← wy, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have rel : P * W = W * B + X * (A-C) * Yᵀ := by
    unfold W
    rw [Matrix.mul_add, Matrix.add_mul, cross, ← Matrix.mul_assoc P X, left,
      Matrix.mul_assoc X Yᵀ, right, ← Matrix.mul_assoc X C, Matrix.mul_sub,
      Matrix.sub_mul, add_assoc, add_sub_cancel]
  have h := congrArg (fun D : Matrix m m ℝ => (D * W⁻¹).trace) rel
  change (P * W * W⁻¹).trace = ((W * B + X * (A-C) * Yᵀ) * W⁻¹).trace at h
  rw [Matrix.mul_assoc, v, Matrix.mul_one, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_mul_comm (W * B), ← Matrix.mul_assoc, u, Matrix.one_mul,
    Matrix.trace_mul_comm _ W⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ix,
    Matrix.trace_mul_comm _ Yᵀ, ← Matrix.mul_assoc, yy, Matrix.one_mul,
    Matrix.trace_sub] at h
  linarith

end BookMatrix
#print axioms BookMatrix.trace_difference
