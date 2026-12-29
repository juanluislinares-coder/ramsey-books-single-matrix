import Piezas

set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # The spring law and the spectral hole
Put a spring of strength `u i j` (missing pages) between the points `i` and `j`. Then
`‖T x‖² = ‖x‖² + 4·(energy of the springs)`, that is `T² = I + 4L` with `L` the Laplacian of the missing pages. -/
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `T x` for a real vector `x`. -/
def app (e : ℤ) (r : V → V → Bool) (x : V → ℝ) (i : V) : ℝ := ∑ j, (T e r i j : ℝ) * x j

/-- `T²` entry. -/
def Q (e : ℤ) (r : V → V → Bool) (i j : V) : ℤ := ∑ k, T e r i k * T e r k j

theorem Q_symm (e : ℤ) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : Q e r i j = Q e r j i :=
  sum_congr rfl fun k _ => by rw [T_symm e hr i k, T_symm e hr k j]; ring

theorem norm_app (e : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (x : V → ℝ) :
    ∑ k, app e r x k ^ 2 = ∑ i, ∑ j, (Q e r i j : ℝ) * (x i * x j) := by
  have h : ∀ k, app e r x k ^ 2 = ∑ i, ∑ j, ((T e r i k : ℝ) * T e r k j) * (x i * x j) := by
    intro k
    rw [pow_two, app, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [T_symm e hr k i]; ring
  rw [sum_congr rfl (fun k _ => h k), sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, Q]; push_cast; rfl

/-- **Spring law, general form**: any coloring of any number of points, any real vector. -/
theorem spring_general (e : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (x : V → ℝ) :
    2 * ∑ k, app e r x k ^ 2
      = 2 * ∑ i, ((∑ j, Q e r i j : ℤ) : ℝ) * x i ^ 2 - ∑ i, ∑ j, (Q e r i j : ℝ) * (x i - x j) ^ 2 := by
  rw [norm_app e r hr]
  have a : ∑ i, ∑ j, (Q e r i j : ℝ) * x j ^ 2 = ∑ i, ((∑ j, Q e r i j : ℤ) : ℝ) * x i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    push_cast; rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [Q_symm e hr j i]
  have b : ∑ i, ∑ j, (Q e r i j : ℝ) * x i ^ 2 = ∑ i, ((∑ j, Q e r i j : ℤ) : ℝ) * x i ^ 2 :=
    sum_congr rfl fun i _ => by push_cast; rw [sum_mul]
  have c : ∑ i, ∑ j, (Q e r i j : ℝ) * (x i - x j) ^ 2 = ∑ i, ∑ j, (Q e r i j : ℝ) * x i ^ 2
      + ∑ i, ∑ j, (Q e r i j : ℝ) * x j ^ 2 - 2 * ∑ i, ∑ j, (Q e r i j : ℝ) * (x i * x j) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [c, a, b]; ring

/-- Energy of the springs, over ordered pairs. -/
def energy (a b : ℕ) (r : V → V → Bool) (x : V → ℝ) : ℝ := ∑ i, ∑ j, (u a b r i j : ℝ) * (x i - x j) ^ 2

/-- **Spring law.** `2(a+b)` points and every row of `T` adding `ε = ±1`: `‖Tx‖² = ‖x‖² + 2·energy`
    (`energy` counts each pair twice). -/
theorem spring (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε) (x : V → ℝ) :
    ∑ k, app ((b:ℤ) - a) r x k ^ 2 = ∑ i, x i ^ 2 + 2 * energy a b r x := by
  have row : ∀ i, ∑ j, T ((b:ℤ) - a) r i j = ε := fun i => by rw [T_row, T_diag]; have := Y i; linarith
  have one : ∀ i, ∑ j, Q ((b:ℤ) - a) r i j = 1 := by
    intro i; unfold Q; rw [sum_comm]
    simp only [← mul_sum, row, ← sum_mul]
    rcases he with h | h <;> subst h <;> norm_num
  have off : ∀ i j, (Q ((b:ℤ) - a) r i j : ℝ) * (x i - x j) ^ 2 = -4 * ((u a b r i j : ℝ) * (x i - x j) ^ 2) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · have g : Q ((b:ℤ) - a) r i j = -4 * u a b r i j := by
        unfold Q; rw [gram a b r hr i j h, u, if_neg h, cV]; push_cast; ring
      rw [g]; push_cast; ring
  have G := spring_general ((b:ℤ) - a) r hr x
  have e1 : ∑ i, ((∑ j, Q ((b:ℤ) - a) r i j : ℤ) : ℝ) * x i ^ 2 = ∑ i, x i ^ 2 :=
    sum_congr rfl fun i _ => by rw [one i]; simp
  have e2 : ∑ i, ∑ j, (Q ((b:ℤ) - a) r i j : ℝ) * (x i - x j) ^ 2 = -4 * energy a b r x := by
    unfold energy; rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => off i j
  rw [e1, e2] at G
  linarith

theorem u_nonneg (a b : ℕ) (r : V → V → Bool) (av : Avoids a b r) (i j : V) : 0 ≤ u a b r i j := by
  unfold u
  by_cases h : i = j
  · rw [if_pos h]
  · rw [if_neg h]
    have A := av i j h
    cases c : r i j <;> simp [c] at A ⊢ <;> omega

/-- `T` never shortens a vector. -/
theorem expands (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (av : Avoids a b r) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε) (x : V → ℝ) :
    ∑ i, x i ^ 2 ≤ ∑ k, app ((b:ℤ) - a) r x k ^ 2 := by
  rw [spring a b r hr cV ε he Y x]
  have : 0 ≤ energy a b r x := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast u_nonneg a b r av i j) (sq_nonneg _)
  linarith

/-- It keeps the length exactly for the vectors that are constant along every edge with missing pages. -/
theorem keeps_iff (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (av : Avoids a b r) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε) (x : V → ℝ) :
    ∑ k, app ((b:ℤ) - a) r x k ^ 2 = ∑ i, x i ^ 2 ↔ ∀ i j, u a b r i j ≠ 0 → x i = x j := by
  rw [spring a b r hr cV ε he Y x]
  have nn : ∀ i j, 0 ≤ (u a b r i j : ℝ) * (x i - x j) ^ 2 := fun i j =>
    mul_nonneg (by exact_mod_cast u_nonneg a b r av i j) (sq_nonneg _)
  constructor
  · intro h i j ne
    have z : energy a b r x = 0 := by linarith
    have z1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).1 z i (mem_univ i)
    have z2 := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 z1 j (mem_univ j)
    rcases mul_eq_zero.1 z2 with h | h
    · exact absurd (by exact_mod_cast h) ne
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 h; linarith
  · intro h
    have : energy a b r x = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      by_cases k : u a b r i j = 0
      · rw [k]; simp
      · rw [h i j k]; simp
    rw [this]; ring

/-- **The hole.** No eigenvalue of `T` lies strictly between `-1` and `1`. -/
theorem hole (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (av : Avoids a b r) (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε)
    (x : V → ℝ) (x0 : x ≠ 0) (t : ℝ) (ei : ∀ i, app ((b:ℤ) - a) r x i = t * x i) : 1 ≤ |t| := by
  have E := expands a b r hr cV av ε he Y x
  have q : ∑ k, app ((b:ℤ) - a) r x k ^ 2 = t ^ 2 * ∑ i, x i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [ei k, mul_pow]
  rw [q] at E
  have pos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, by have : x i ≠ 0 := hi; positivity⟩
  have : 1 ≤ t ^ 2 := by nlinarith
  exact (one_le_sq_iff_one_le_abs t).1 this

end BookMatrix

#print axioms BookMatrix.spring_general
#print axioms BookMatrix.spring
#print axioms BookMatrix.keeps_iff
#print axioms BookMatrix.hole
