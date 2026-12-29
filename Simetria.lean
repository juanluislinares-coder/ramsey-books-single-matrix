import SimetriaBase
import SimetriaDos
import SimetriaPuente
import SimetriaTrazas

/-! # Simetría espectral de las dos mitades
La prolongación construida a partir del núcleo entrelaza simultáneamente
los dos bloques de signos y las dos laplacianas. Se tratan los rangos
completo y deficiente en una o dos unidades. -/

namespace BookMatrix
open Matrix
variable {m : Type} [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1800000

private theorem transfer_poly (P W B : Matrix m m ℝ)
    (unit : IsUnit W.det) (comm : P * W = W * B) :
    P.charpoly = B.charpoly := by
  have h : W * (B * W⁻¹) = P := by
    rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc, mul_nonsing_inv W unit, Matrix.mul_one]
  calc
    P.charpoly = (W * (B * W⁻¹)).charpoly := by rw [h]
    _ = B.charpoly := by
      rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul W unit, Matrix.mul_one]

private theorem transfer_lap (P Q B L₁ L₂ W : Matrix m m ℝ)
    (h1 : P * P + Q * Qᵀ = 1 + (4:ℝ) • L₁)
    (h2 : Qᵀ * Q + B * B = 1 + (4:ℝ) • L₂)
    (comm : P * W = W * B) (gram : Q * Qᵀ * W = W * (Qᵀ * Q)) :
    L₁ * W = W * L₂ := by
  have ww : P * P * W = W * (B * B) := by
    rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, comm, Matrix.mul_assoc]
  have key : (1 + (4:ℝ) • L₁) * W = W * (1 + (4:ℝ) • L₂) := by
    rw [← h1, ← h2, Matrix.add_mul, Matrix.mul_add, ww, gram, add_comm]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul] at key
  exact smul_right_injective _ (by norm_num : (4:ℝ) ≠ 0) (add_left_cancel key)

/-- El teorema 10, con las hipótesis de bloque obtenidas de las dos mitades.
La igualdad de polinomios característicos conserva todas las multiplicidades. -/
theorem mirror_two (P Q R L₁ L₂ : Matrix m m ℝ) (a b : ℕ) (δ ρ : ℤ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm : Fintype.card m = a+b)
    (hr : ρ = 1 ∨ ρ = -1) (he : Even δ) (hd : 2 * δ - ((b:ℤ) - a) = ρ)
    (hs : Pᵀ = P) (ht : Rᵀ = R) (hp : ∀ i, P i i = (δ:ℝ)) (hr' : ∀ i, R i i = (δ:ℝ))
    (sp : ∀ i j, i ≠ j → P i j = 1 ∨ P i j = -1)
    (sr : ∀ i j, i ≠ j → R i j = 1 ∨ R i j = -1)
    (off : P * Q + Q * R = 0)
    (h1 : P * P + Q * Qᵀ = 1 + (4:ℝ) • L₁)
    (h2 : Qᵀ * Q + R * R = 1 + (4:ℝ) • L₂) :
    P * Q = -(Q * R) ∧ L₁ * Q = Q * L₂ ∧
    (a+b ≤ Q.rank + 2 → b = a+1 ∧ P.charpoly = (-R).charpoly ∧ L₁.charpoly = L₂.charpoly) := by
  let B := -R
  have sb : Bᵀ = B := by unfold B; rw [transpose_neg, ht]
  have bb : B * B = R * R := by
    unfold B
    rw [Matrix.neg_mul, Matrix.mul_neg]
    ext i j
    simp only [Matrix.neg_apply, neg_neg]
  have cross : P * Q = Q * B := by
    unfold B
    rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]
    exact off
  have cross' : Qᵀ * P = B * Qᵀ := by
    simpa only [transpose_mul, hs, sb] using congrArg Matrix.transpose cross
  rw [← bb] at h2
  refine ⟨eq_neg_iff_add_eq_zero.mpr off,
    transfer_lap P Q B L₁ L₂ Q h1 h2 cross (Matrix.mul_assoc Q Qᵀ Q), ?_⟩
  intro low
  -- X e Y tienen tantas columnas como unidades faltan en el rango del cruce.
  let k := Fintype.card m - Q.rank
  have hk : k ≤ 2 := by unfold k; omega
  have size : Q.rank + k = Fintype.card m :=
    Nat.add_sub_of_le (Matrix.rank_le_card_width Q)
  obtain ⟨X,xx,qx,coverX⟩ := ker_frame Qᵀ k (by rw [rank_transpose]; exact size)
  obtain ⟨Y,yy,qy,coverY⟩ := ker_frame Q k size
  have xq : Xᵀ * Q = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose qx
  have yq : Yᵀ * Qᵀ = 0 := by
    simpa only [transpose_mul, transpose_zero] using congrArg Matrix.transpose qy
  let A := Xᵀ * P * X
  let C := Yᵀ * B * Y
  have sa : Aᵀ = A := by
    unfold A
    rw [transpose_mul, transpose_mul, hs, transpose_transpose, Matrix.mul_assoc]
  have sc : Cᵀ = C := by
    unfold C
    rw [transpose_mul, transpose_mul, sb, transpose_transpose, Matrix.mul_assoc]
  have left : P * X = X * A := frame_restrict P Qᵀ B X cross' qx coverX
  have right : B * Y = Y * C := frame_restrict B Q P Y cross.symm qy coverY
  have right' : Yᵀ * B = C * Yᵀ := by
    simpa only [transpose_mul, sb, sc] using congrArg Matrix.transpose right
  -- Diferencias de momentos en ambos núcleos.
  have hu : IsUnit (Q + X * Yᵀ).det := by
    simpa only [Matrix.mul_one] using
      extension_unit Q X Y 1 xx xq coverY (by simp)
  have t1 := trace_difference P Q B X Y A C cross left right' yy qy hu
  have t2 := trace_difference (P * P) Q (B * B) X Y (A * A) (C * C)
    (by rw [Matrix.mul_assoc, cross, ← Matrix.mul_assoc, cross, Matrix.mul_assoc])
    (by rw [Matrix.mul_assoc, left, ← Matrix.mul_assoc, left, Matrix.mul_assoc])
    (by rw [← Matrix.mul_assoc, right', Matrix.mul_assoc, right', ← Matrix.mul_assoc])
    yy qy hu
  obtain ⟨tp,qp⟩ := signed_trace P δ hs hp sp
  obtain ⟨tr,qr⟩ := signed_trace R δ ht hr' sr
  have tb : B.trace = Fintype.card m * (-(δ:ℝ)) := by
    unfold B
    rw [Matrix.trace_neg, tr, mul_neg]
  have u := (trace_square_small hk A sa).trans
    (mul_le_mul_of_nonneg_left (restrict_trace_le P X A hs sa xx left) (by norm_num))
  have v := (trace_square_small hk C sc).trans
    (mul_le_mul_of_nonneg_left (restrict_trace_le B Y C sb sc yy right) (by norm_num))
  rw [tp, tb] at t1
  rw [qp] at u
  rw [bb, qr] at v
  obtain ⟨gap,dz⟩ := gap_of_bounds a b δ ρ ha hab hr he hd A.trace C.trace
    (Fintype.card m) (by exact_mod_cast hm) t1.symm u v
  have eq1 : A.trace = C.trace := by
    rw [dz, Int.cast_zero, neg_zero, mul_zero, sub_self] at t1
    exact sub_eq_zero.mp t1.symm
  have eq2 : (A*A).trace = (C*C).trace := by
    rw [qp, bb, qr, sub_self] at t2
    exact sub_eq_zero.mp t2.symm
  -- El mismo cambio de base sirve para los dos pares de matrices.
  obtain ⟨Z,hz,link⟩ := intertwine_small hk A C sa sc eq1 eq2
  let W := Q + X * Z * Yᵀ
  have hw : IsUnit W.det := extension_unit Q X Y Z xx xq coverY hz
  have linkW : P * W = W * B :=
    extend_intertwining P Q B X Y A C Z cross left right' link
  have gram : Q * Qᵀ * W = W * (Qᵀ * Q) := by
    unfold W
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Q Qᵀ Q,
      Matrix.mul_assoc Q Qᵀ, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ, qx,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc (X*Z),
      ← Matrix.mul_assoc Yᵀ, yq, Matrix.zero_mul, Matrix.mul_zero]
  exact ⟨gap, transfer_poly P W B hw linkW,
    transfer_poly L₁ W L₂ hw (transfer_lap P Q B L₁ L₂ W h1 h2 linkW gram)⟩

end BookMatrix
#print axioms BookMatrix.mirror_two
