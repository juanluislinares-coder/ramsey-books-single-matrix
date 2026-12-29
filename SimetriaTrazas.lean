import Espejo

/-! T10. Restricción del segundo momento y exclusión de diferencias grandes. -/

namespace BookMatrix
open Matrix
set_option maxHeartbeats 1200000

variable {m n : Type} [Fintype m] [Fintype n]

/-- La traza del cuadrado de una matriz simétrica es no negativa. -/
theorem symm_trace_nonneg (P : Matrix m m ℝ) (hs : Pᵀ = P) : 0 ≤ (P * P).trace := by
  apply Finset.sum_nonneg
  intro i _
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  have h : P j i = P i j := congrArg (fun C : Matrix m m ℝ => C i j) hs
  rw [h]
  exact mul_self_nonneg _

theorem signed_trace (P : Matrix m m ℝ) (d : ℝ)
    (hs : Pᵀ = P) (hd : ∀ i, P i i = d)
    (h : ∀ i j, i ≠ j → P i j = 1 ∨ P i j = -1) :
    P.trace = Fintype.card m * d ∧
    (P*P).trace = Fintype.card m * (Fintype.card m - 1 + d^2 : ℝ) := by
  classical
  have hf (i j : m) :
      P i j * P j i = 1 + if i = j then d^2 - 1 else 0 := by
    have hr : P j i = P i j := congrArg (fun C : Matrix m m ℝ => C i j) hs
    rw [hr]
    by_cases hij : i = j
    · rw [hij, hd, if_pos rfl]; ring
    · rw [if_neg hij]
      rcases h i j hij with ho | ho <;> rw [ho] <;> norm_num
  constructor
  · simp [Matrix.trace, hd]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hf, Finset.sum_add_distrib]
    simp
    ring

theorem restrict_trace_le [DecidableEq n] (P : Matrix m m ℝ)
    (X : Matrix m n ℝ) (A : Matrix n n ℝ) (hs : Pᵀ = P) (ha : Aᵀ = A)
    (xx : Xᵀ * X = 1) (left : P * X = X * A) :
    (A*A).trace ≤ (P*P).trace := by
  let D := P - X * A * Xᵀ
  have hd : Dᵀ = D := by
    unfold D
    rw [transpose_sub, hs, transpose_mul, transpose_mul, transpose_transpose, ha,
      ← Matrix.mul_assoc]
  have hx : D * X = 0 := by
    unfold D
    rw [Matrix.sub_mul, left, Matrix.mul_assoc, xx, Matrix.mul_one, sub_self]
  have h := symm_trace_nonneg D hd
  have hh : D * D = D * P := by
    calc
      D * D = D * (P - X * A * Xᵀ) := rfl
      _ = _ := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                       hx, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [hh] at h
  unfold D at h
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (X * A * Xᵀ) P, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, left, Matrix.trace_mul_comm _ Xᵀ, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, xx, Matrix.one_mul] at h
  exact sub_nonneg.mp h

theorem trace_square_small {k : ℕ} (hk : k ≤ 2)
    (A : Matrix (Fin k) (Fin k) ℝ) (ha : Aᵀ = A) :
    A.trace ^ 2 ≤ 2 * (A * A).trace := by
  interval_cases k
  · simp [Matrix.trace]
  · simp [Matrix.trace, Matrix.mul_apply]
    nlinarith [sq_nonneg (A 0 0)]
  · have a : A 1 0 = A 0 1 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 1) ha
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, a]
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]

/-- Si ambos núcleos tienen dimensión a lo sumo dos, la diagonal común
es nula y la separación entre los tamaños de los libros es uno. -/
theorem gap_of_bounds (a b : ℕ) (δ ρ : ℤ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hr : ρ = 1 ∨ ρ = -1) (he : Even δ) (hd : 2 * δ - ((b:ℤ) - a) = ρ)
    (u v M : ℝ) (hm : M = ↑(a + b)) (ht : u - v = M * δ - M * (-δ))
    (hu : u^2 ≤ 2 * (M * (M-1+(δ:ℝ)^2)))
    (hv : v^2 ≤ 2 * (M * (M-1+(δ:ℝ)^2))) :
    b = a + 1 ∧ δ = 0 := by
  obtain ⟨t, ht'⟩ := he
  by_cases dz : δ = 0
  · omega
  exfalso
  have h5 : (5:ℝ) ≤ M := by rw [hm]; exact_mod_cast (show 5 ≤ a + b by omega)
  have h2 : (2:ℝ) ≤ δ := by exact_mod_cast (show 2 ≤ δ by omega)
  have g : (4:ℝ) ≤ (δ:ℝ)^2 := by nlinarith
  have g' : 2 * (M - 1 + (δ:ℝ)^2) < M * (δ:ℝ)^2 := by nlinarith
  have g'' := mul_lt_mul_of_pos_left g' (show 0 < M by linarith)
  have t2 := congrArg (fun x : ℝ => x^2) ht
  dsimp at t2
  nlinarith [sq_nonneg (u + v)]

end BookMatrix
#print axioms BookMatrix.gap_of_bounds
