import MatrizUnica3
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2000000
open Finset BigOperators

/-! # Quantitative stability for book Ramsey colorings
`N ≥ 2(a+b) - s`, no red `B_a`, no blue `B_b`: the coloring is quasirandom with error `O(√((s+1)N))`. -/
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sq_expand {R : Type} [CommRing R] (M : V → V → R) (sy : ∀ i j, M i j = M j i) (w : V → R) :
    ∑ i, (∑ j, M i j * w j) ^ 2 = ∑ i, ∑ j, (∑ k, M i k * M k j) * (w i * w j) := by
  have h : ∀ k, (∑ j, M k j * w j) ^ 2 = ∑ i, ∑ j, M i k * M k j * (w i * w j) := by
    intro k
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sy i k]; ring
  rw [sum_congr rfl fun k _ => h k, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_mul]

omit [DecidableEq V] in
theorem dbl {R : Type} [CommRing R] (s : R) (w : V → R) : ∑ i, ∑ j, s * (w i * w j) = s * (∑ i, w i) ^ 2 := by
  rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- **Almost obtuse rows.** If distinct rows of a symmetric matrix have inner products at most `s`, then
    `|Mv|² ≤ 2 ∑ |rowᵢ|² vᵢ² + 2 s (∑ |vᵢ|)²`. -/
theorem almost_obtuse (M : V → V → ℝ) (sy : ∀ i j, M i j = M j i) (s : ℝ) (s0 : 0 ≤ s)
    (ob : ∀ i j, i ≠ j → ∑ k, M i k * M k j ≤ s) (v : V → ℝ) :
    ∑ i, (∑ j, M i j * v j) ^ 2 ≤ 2 * ∑ i, (∑ k, M i k * M k i) * v i ^ 2 + 2 * s * (∑ i, |v i|) ^ 2 := by
  have p := sq_expand M sy (fun i => |v i|)
  have nn : 0 ≤ ∑ i, (∑ j, M i j * |v j|) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [p] at nn
  rw [sq_expand M sy v]
  have t : ∀ i j, (∑ k, M i k * M k j) * (v i * v j) + (∑ k, M i k * M k j) * (|v i| * |v j|) ≤
      (if i = j then 2 * ((∑ k, M i k * M k i) * v i ^ 2) else 0) + 2 * s * (|v i| * |v j|) := by
    intro i j
    have q0 : 0 ≤ |v i| * |v j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    by_cases h : i = j
    · subst h; rw [if_pos rfl, abs_mul_abs_self]
      nlinarith [mul_self_nonneg (v i), mul_nonneg s0 (mul_self_nonneg (v i))]
    · rw [if_neg h, ← mul_add, zero_add]
      have q1 : 0 ≤ v i * v j + |v i| * |v j| := by rw [← abs_mul]; linarith [neg_abs_le (v i * v j)]
      have q2 : v i * v j + |v i| * |v j| ≤ 2 * (|v i| * |v j|) := by rw [← abs_mul]; linarith [le_abs_self (v i * v j)]
      calc _ ≤ s * (v i * v j + |v i| * |v j|) := mul_le_mul_of_nonneg_right (ob i j h) q1
        _ ≤ s * (2 * (|v i| * |v j|)) := mul_le_mul_of_nonneg_left q2 s0
        _ = _ := by ring
  have S := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => t i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at S
  rw [dbl (2 * s) (fun i => |v i|), ← mul_sum] at S
  linarith

theorem almost_obtuse_nonneg (M : V → V → ℤ) (sy : ∀ i j, M i j = M j i) (s : ℤ) (s0 : 0 ≤ s)
    (ob : ∀ i j, i ≠ j → ∑ k, M i k * M k j ≤ s) (u : V → ℤ) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, (∑ j, M i j * u j) ^ 2 ≤ ∑ i, (∑ k, M i k * M k i) * u i ^ 2 + s * (∑ i, u i) ^ 2 := by
  rw [sq_expand M sy u, ← dbl s u, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have t : ∀ j, (∑ k, M i k * M k j) * (u i * u j) ≤ (if i = j then (∑ k, M i k * M k i) * u i ^ 2 else 0) + s * (u i * u j) := by
    intro j
    have q := mul_nonneg s0 (mul_nonneg (hu i) (hu j))
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; nlinarith
    · rw [if_neg h, zero_add]; exact mul_le_mul_of_nonneg_right (ob i j h) (mul_nonneg (hu i) (hu j))
  have S := sum_le_sum fun j (_ : j ∈ univ) => t j
  simpa only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] using S

variable (a b s : ℕ) (r : V → V → Bool)

theorem rows (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s) (i j : V) (h : i ≠ j) :
    ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j ≤ s := by
  have c := (criterion a b r hr).1 av i j h
  have : 2 * ((a:ℤ) + b) ≤ Fintype.card V + s := by exact_mod_cast lev
  linarith

/-- **Spread.** `|Tv|² ≤ 2 ∑ (N - 1 + Tᵢᵢ²) vᵢ² + 2 s (∑ |vᵢ|)²` for every real vector `v`. -/
theorem spread_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s) (v : V → ℝ) :
    ∑ i, (∑ j, (T ((b:ℤ) - a) r i j : ℝ) * v j) ^ 2 ≤
      2 * ∑ i, ((Fintype.card V : ℝ) - 1 + (T ((b:ℤ) - a) r i i : ℝ) ^ 2) * v i ^ 2 + 2 * (s:ℝ) * (∑ i, |v i|) ^ 2 := by
  have h := almost_obtuse (fun i j => (T ((b:ℤ) - a) r i j : ℝ)) (fun i j => by simp only [T_symm _ hr i j]) (s:ℝ) (Nat.cast_nonneg s)
    (fun i j h => by have q := rows a b s r hr av lev i j h; beta_reduce; exact_mod_cast q) v
  have dg : ∀ i, ∑ k, (T ((b:ℤ) - a) r i k : ℝ) * (T ((b:ℤ) - a) r k i : ℝ) =
      (Fintype.card V : ℝ) - 1 + (T ((b:ℤ) - a) r i i : ℝ) ^ 2 := by
    intro i; exact_mod_cast T_sq_diag ((b:ℤ) - a) r hr i
  simp only [dg] at h
  exact h

/-- Mean square of the diagonal. -/
theorem diag_mean_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (pos : 0 < Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) :
    9 * ∑ i, T ((b:ℤ) - a) r i i ^ 2 ≤ 16 * ((s:ℤ) + 1) * (Fintype.card V : ℤ) ^ 2 := by
  have m0 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, miss a b r i j := by
    refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
    have h := av i j (ne_of_mem_erase hj).symm
    unfold miss
    cases u : r i j
    · have := h.2 u; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := h.1 u; simp only [↓reduceIte]; omega
  have c0 : 0 ≤ (Fintype.card V : ℤ) - 2 * ((a:ℤ) + b) + s := by
    have : 2 * ((a:ℤ) + b) ≤ Fintype.card V + s := by exact_mod_cast lev
    linarith
  have N1 : (1:ℤ) ≤ Fintype.card V := by exact_mod_cast pos
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have B := balance a b ((Fintype.card V : ℤ) - 2 * ((a:ℤ) + b)) r hr (by ring) pos
  set e : ℤ := (b:ℤ) - a
  set N : ℤ := (Fintype.card V : ℤ) with hN
  set L : ℤ := (s:ℤ) + 1 with hL
  have q : ∑ i, 9 * T e r i i ^ 2 ≤ ∑ i, (2 * (3 * T e r i i - 2 * e) ^ 2 + 8 * e ^ 2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (3 * T e r i i - 4 * e)]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hN] at q
  have k0 : -((N - 2 * ((a:ℤ) + b) - 1) * (N - 1)) ≤ L * (N - 1) := by
    nlinarith [mul_nonneg c0 (show (0:ℤ) ≤ N - 1 by linarith)]
  have k1 : N * (e ^ 2 - 3 * ((N - 2 * ((a:ℤ) + b) - 1) * (N - 1))) ≤ N * (L * N + 3 * (L * N)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  have k2 : N * e ^ 2 ≤ N * (L * N) := mul_le_mul_of_nonneg_left sm (by linarith)
  nlinarith

/-- One point, red side. -/
theorem degree_red_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) (x : V)
    (h1 : (b:ℤ) - a ≤ T ((b:ℤ) - a) r x x) (h2 : 0 ≤ T ((b:ℤ) - a) r x x + ((b:ℤ) - a) + 1 - s) :
    (T ((b:ℤ) - a) r x x + ((b:ℤ) - a) + 1 - s) ^ 2 ≤ 122 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) := by
  have dm := diag_mean_stable a b s r hr av lev (by omega) sm
  have ob := rows a b s r hr av lev
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have N2 : (2:ℤ) ≤ Fintype.card V := by exact_mod_cast two
  set e : ℤ := (b:ℤ) - a
  set N : ℤ := (Fintype.card V : ℤ) with hN
  set L : ℤ := (s:ℤ) + 1 with hL
  set t : ℤ := T e r x x with ht
  let u : V → ℤ := fun w => 1 + BookMatrix.s r x w - if x = w then 1 else 0
  have uv : ∀ w, u w = 0 ∨ (u w = 2 ∧ x ≠ w ∧ BookMatrix.s r x w = 1) := by
    intro w
    by_cases h : x = w
    · left; subst h; simp [u, s_diag]
    · cases q : r x w
      · left; simp [u, BookMatrix.s, h, q]
      · right; refine ⟨?_, h, ?_⟩ <;> simp [u, BookMatrix.s, h, q]
  have u0 : ∀ w, 0 ≤ u w := fun w => by rcases uv w with h | h <;> [rw [h]; rw [h.1]]; norm_num
  have u2 : ∀ w, u w ^ 2 = 2 * u w := fun w => by rcases uv w with h | h <;> [rw [h]; rw [h.1]] <;> norm_num
  have ul : ∀ w, u w ≤ 2 := fun w => by rcases uv w with h | h <;> [rw [h]; rw [h.1]]; norm_num
  have sU : ∑ w, u w = N - 1 + (t - e) := by
    simp only [u, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [show ∑ j, BookMatrix.s r x j = d r x from rfl, ht, T_diag]; ring
  have UN : ∑ w, u w ≤ 2 * N := by
    refine (sum_le_sum fun w _ => ul w).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← hN]; linarith
  have Tu : ∀ z, u z * (t + e + 1 - s) ≤ u z * (2 * T e r z z - ∑ w, T e r z w * u w) := by
    intro z
    rcases uv z with h | ⟨h, xz, sx⟩
    · rw [h]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (u0 z)
      have zx : T e r z x = 1 := by rw [T_off e r xz.symm, s_symm hr z x, sx]
      have w1 : ∀ w, T e r z w * u w = T e r z w + T e r z w * T e r w x - (if x = w then T e r z w * (t + 1) else 0) := by
        intro w
        by_cases h' : x = w
        · subst h'; simp only [u, s_diag, ↓reduceIte]; rw [← ht]; ring
        · simp only [u, h', ↓reduceIte]; rw [T_off e r (Ne.symm h'), s_symm hr w x]; ring
      have Q := ob z x xz.symm
      rw [sum_congr rfl fun w _ => w1 w, sum_sub_distrib, sum_add_distrib, T_row, sum_ite_eq, if_pos (mem_univ x), zx]
      linarith
  set U : ℤ := ∑ w, u w with hU
  set S2 : ℤ := ∑ i, T e r i i ^ 2 with hS
  have su2 : ∑ w, u w ^ 2 = 2 * U := by rw [hU, mul_sum]; exact sum_congr rfl fun w _ => u2 w
  have U1 : N - 1 ≤ U := by rw [sU]; linarith
  have P := sum_le_sum fun z (_ : z ∈ univ) => Tu z
  rw [← sum_mul, ← hU] at P
  have P' : ∑ z, u z * (2 * T e r z z - ∑ w, T e r z w * u w) = 2 * ∑ z, u z * T e r z z - ∑ z, u z * ∑ w, T e r z w * u w := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [P'] at P
  have A := sum_mul_sq_le_sq_mul_sq univ u (fun z => T e r z z)
  have B := sum_mul_sq_le_sq_mul_sq univ u (fun z => ∑ w, T e r z w * u w)
  have C := almost_obtuse_nonneg (T e r) (T_symm e hr) (s:ℤ) s0 ob u u0
  rw [su2] at A B
  rw [← hU] at C
  have D : ∑ i, (∑ k, T e r i k * T e r k i) * u i ^ 2 ≤ 2 * (N - 1) * U + 4 * S2 := by
    rw [hU, hS, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [T_sq_diag e r hr i, u2 i, ← hN]
    nlinarith [mul_nonneg (sq_nonneg (T e r i i)) (show 0 ≤ 2 - u i by linarith [ul i])]
  set α : ℤ := ∑ z, u z * T e r z z
  set β : ℤ := ∑ z, u z * ∑ w, T e r z w * u w
  set y : ℤ := t + e + 1 - s with hy
  have U0 : 0 < U := by linarith
  have S0 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
  have C' : (s:ℤ) * U ^ 2 ≤ s * (2 * N * U) := mul_le_mul_of_nonneg_left (by nlinarith) s0
  have D' : ∑ i, (∑ j, T e r i j * u j) ^ 2 ≤ 2 * (L * N) * U + 4 * S2 := by
    have : 2 * (L * N) * U = 2 * N * U + s * (2 * N * U) := by rw [hL]; ring
    nlinarith
  have B' : β ^ 2 ≤ 2 * U * (2 * (L * N) * U + 4 * S2) := B.trans (mul_le_mul_of_nonneg_left D' (by linarith))
  have F : (U * y) ^ 2 ≤ 8 * α ^ 2 + 2 * β ^ 2 := by
    have : (U * y) ^ 2 ≤ (2 * α - β) ^ 2 := pow_le_pow_left₀ (mul_nonneg U0.le h2) P 2
    nlinarith [sq_nonneg (2 * α + β)]
  have K : U * (U * y ^ 2) ≤ U * (8 * (L * N) * U + 32 * S2) := by nlinarith
  have K' := le_of_mul_le_mul_left K U0
  have LN : 0 ≤ L * N := mul_nonneg (by linarith) (by linarith)
  have E1 : 512 * (L * N) * N ≤ 1024 * (L * N) * U := by nlinarith [mul_nonneg LN (show 0 ≤ 2 * U - N by linarith)]
  have dm' : 9 * S2 ≤ 16 * (L * N) * N := by nlinarith
  have G' : U * (9 * y ^ 2) ≤ U * (1096 * (L * N)) := by nlinarith
  have := le_of_mul_le_mul_left G' U0
  linarith

theorem T_swap (e : ℤ) (r : V → V → Bool) (i j : V) : T (-e) (fun x y => !r x y) i j = -T e r i j := by
  have hs : ∀ i j, BookMatrix.s (fun x y => !r x y) i j = -BookMatrix.s r i j := by
    intro i j; unfold BookMatrix.s; by_cases h : i = j <;> cases q : r i j <;> simp [h, q]
  have hd : d (fun x y => !r x y) i = -d r i := by unfold d; rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => hs i k
  unfold T; rw [hs, hd]; by_cases h : i = j <;> simp [h]; ring

theorem Avoids_swap {a b : ℕ} {r : V → V → Bool} (av : Avoids a b r) : Avoids b a (fun x y => !r x y) := by
  intro x y h
  have p1 : redPages (fun x y => !r x y) x y = bluePages r x y := by simp [pagesOf]
  have p2 : bluePages (fun x y => !r x y) x y = redPages r x y := by simp [pagesOf]
  rw [p1, p2]
  have := av x y h
  refine ⟨fun q => this.2 (by simpa using q), fun q => this.1 (by simpa using q)⟩

/-- **Every point is balanced.** `Tₓₓ² ≤ 171 (s+1) N`. -/
theorem degrees_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) (x : V) :
    T ((b:ℤ) - a) r x x ^ 2 ≤ 171 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) := by
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have sN' : (s:ℤ) ≤ Fintype.card V := by exact_mod_cast sN
  have ss : (s:ℤ) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V := by nlinarith
  have fin : ∀ (t e M : ℤ), e ^ 2 ≤ M → (s:ℤ) ^ 2 ≤ M → 0 ≤ t →
      (e ≤ t → 0 ≤ t + e + 1 - s → (t + e + 1 - s) ^ 2 ≤ 122 * M) → t ^ 2 ≤ 171 * M := by
    intro t e M eM sM t0 H
    have M0 : 0 ≤ M := (sq_nonneg _).trans eM
    have a2 := sq_abs e
    have a0 := abs_nonneg e
    have a1 := neg_abs_le e
    have cs : (|e| + s) ^ 2 ≤ 4 * M := by nlinarith [sq_nonneg (|e| - s)]
    by_cases h : e ≤ t
    · by_cases h' : 0 ≤ t + e + 1 - s
      · have y := H h h'
        have le : t ≤ (t + e + 1 - s) + (|e| + s) := by linarith
        have p2 : t ^ 2 ≤ ((t + e + 1 - s) + (|e| + s)) ^ 2 := pow_le_pow_left₀ t0 le 2
        nlinarith [sq_nonneg (2 * (t + e + 1 - s) - 11 * (|e| + s))]
      · have le : t ≤ |e| + s := by push Not at h'; linarith
        have p2 : t ^ 2 ≤ (|e| + s) ^ 2 := pow_le_pow_left₀ t0 le 2
        linarith
    · have : t ^ 2 ≤ e ^ 2 := by
        push Not at h; nlinarith
      linarith
  rcases le_total 0 (T ((b:ℤ) - a) r x x) with t0 | t0
  · exact fin _ _ _ sm ss t0 fun h h' => degree_red_stable a b s r hr av lev two sm x h h'
  · have sw : T ((a:ℤ) - b) (fun x y => !r x y) x x = -T ((b:ℤ) - a) r x x := by
      rw [show (a:ℤ) - b = -((b:ℤ) - a) by ring]; exact T_swap _ r x x
    have sm' : ((a:ℤ) - b) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V := by nlinarith
    have q := fin (T ((a:ℤ) - b) (fun x y => !r x y) x x) ((a:ℤ) - b) _ sm' ss (by rw [sw]; linarith)
      fun h h' => degree_red_stable b a s _ (fun i j => by rw [hr i j]) (Avoids_swap av) (by omega) two sm' x h h'
    rw [sw] at q; simpa using q

/-- **Order theorem.** `|Tv|² ≤ 346 (s+1) N |v|²`. -/
theorem order_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) (v : V → ℝ) :
    ∑ i, (∑ j, (T ((b:ℤ) - a) r i j : ℝ) * v j) ^ 2 ≤ 346 * (((s:ℝ) + 1) * (Fintype.card V : ℝ)) * ∑ i, v i ^ 2 := by
  refine (spread_stable a b s r hr av lev v).trans ?_
  have cs : (∑ i, |v i|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, v i ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ)) (fun i => |v i|)
    simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] using this
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have V0 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have n0 : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have D : ∑ i, ((Fintype.card V : ℝ) - 1 + (T ((b:ℤ) - a) r i i : ℝ) ^ 2) * v i ^ 2 ≤
      ((Fintype.card V : ℝ) + 171 * (((s:ℝ) + 1) * (Fintype.card V : ℝ))) * ∑ i, v i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have g : (T ((b:ℤ) - a) r i i : ℝ) ^ 2 ≤ 171 * (((s:ℝ) + 1) * (Fintype.card V : ℝ)) := by
      exact_mod_cast degrees_stable a b s r hr av lev two sN sm i
    linarith
  have E := mul_le_mul_of_nonneg_left cs s0
  nlinarith [mul_nonneg (mul_nonneg s0 n0) V0]

/-- **Discrepancy.** Between two disjoint sets: `(red - blue)² ≤ 172 (s+1) N |X| |Y|`. -/
theorem discrepancy_stable (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V)
    (X Y : Finset V) (dj : Disjoint X Y) :
    (∑ x ∈ X, ∑ y ∈ Y, BookMatrix.s r x y) ^ 2 ≤ 172 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * (X.card * Y.card) := by
  have dg := degrees_stable a b s r hr av lev two sN sm
  have ob := rows a b s r hr av lev
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  set e : ℤ := (b:ℤ) - a
  let u : V → ℤ := fun w => if w ∈ Y then 1 else 0
  have h1 : ∑ x ∈ X, ∑ y ∈ Y, BookMatrix.s r x y = ∑ x ∈ X, 1 * ∑ w, T e r x w * u w := by
    refine sum_congr rfl fun x hx => ?_
    simp only [u, mul_ite, mul_one, mul_zero, one_mul, sum_ite_mem, univ_inter]
    exact sum_congr rfl fun y hy => (T_off e r (fun q => by subst q; exact disjoint_left.1 dj hx hy)).symm
  have C := almost_obtuse_nonneg (T e r) (T_symm e hr) (s:ℤ) s0 ob u (fun i => by simp only [u]; split_ifs <;> norm_num)
  have uY : ∑ i, u i = Y.card := by simp [u]
  have YN : (Y.card : ℤ) ≤ Fintype.card V := by exact_mod_cast card_le_univ Y
  have Y0 : (0:ℤ) ≤ Y.card := Nat.cast_nonneg _
  have D : ∑ i, (∑ k, T e r i k * T e r k i) * u i ^ 2 ≤
      ((Fintype.card V : ℤ) + 171 * (((s:ℤ) + 1) * (Fintype.card V : ℤ))) * Y.card := by
    have : ∀ i, (∑ k, T e r i k * T e r k i) * u i ^ 2 ≤
        if i ∈ Y then (Fintype.card V : ℤ) + 171 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) else 0 := by
      intro i
      have g := dg i
      rw [T_sq_diag e r hr i]
      by_cases h : i ∈ Y <;> simp only [u, h, ↓reduceIte]
      · linarith
      · simp
    refine (sum_le_sum fun i _ => this i).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; apply le_of_eq; ring
  have E := sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℤ)) (fun x => ∑ w, T e r x w * u w)
  have F : ∑ x ∈ X, (∑ w, T e r x w * u w) ^ 2 ≤ ∑ x, (∑ w, T e r x w * u w) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _
  rw [uY] at C
  have G : (s:ℤ) * (Y.card:ℤ) ^ 2 ≤ s * (Fintype.card V * Y.card) := mul_le_mul_of_nonneg_left (by nlinarith) s0
  have H : ∑ x ∈ X, (∑ w, T e r x w * u w) ^ 2 ≤ 172 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * Y.card := by
    refine F.trans (C.trans ?_)
    nlinarith
  rw [h1]
  refine E.trans ?_
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  calc (X.card : ℤ) * _ ≤ X.card * (172 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * Y.card) := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    _ = _ := by ring

end BookMatrix
#print axioms BookMatrix.spread_stable
#print axioms BookMatrix.degrees_stable
#print axioms BookMatrix.order_stable
#print axioms BookMatrix.discrepancy_stable
