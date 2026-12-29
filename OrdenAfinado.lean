import OrdenGeneral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 4000000
open Finset BigOperators

/-! # Explicit constants for the order theorem
`N ≥ 2(a+b) - s`, no red `B_a`, no blue `B_b`, `M = (s+1)N`:
`δₓ² ≤ 6M`, `|Tv|² ≤ 14 M |v|²`, and `(red - blue)² ≤ 7 M |X||Y|` between disjoint sets.
The argument looks at one point `x` through the column `σ = S·eₓ` and the all-ones vector off `x`. -/
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]
variable (a b s : ℕ) (r : V → V → Bool)

/-- **One point seen from its red neighbours.** With `n = N - 1`, `y = d r x`, `t = Tₓₓ`, `e = b - a`:
    `(n + y)(t - s)² ≤ 2[(s+1)n² + n(1-2s) + (s-1)y² + n e² + 2 e y]` whenever `t ≥ s`. -/
theorem neighbours_core (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (x : V) (hts : (s:ℤ) ≤ T ((b:ℤ) - a) r x x) :
    ((Fintype.card V : ℤ) - 1 + d r x) * (T ((b:ℤ) - a) r x x - s) ^ 2 ≤
      2 * (((s:ℤ) + 1) * ((Fintype.card V : ℤ) - 1) ^ 2 + ((Fintype.card V : ℤ) - 1) * (1 - 2 * s)
        + ((s:ℤ) - 1) * d r x ^ 2 + ((Fintype.card V : ℤ) - 1) * ((b:ℤ) - a) ^ 2 + 2 * ((b:ℤ) - a) * d r x) := by
  have ob := rows a b s r hr av lev
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have ty0 : T ((b:ℤ) - a) r x x = d r x + ((b:ℤ) - a) := T_diag _ r x
  generalize (b:ℤ) - a = e at *
  generalize hN : (Fintype.card V : ℤ) = N at *
  generalize ht : T e r x x = t at *
  generalize hy : d r x = y at *
  have ty : t = y + e := ty0
  obtain ⟨σ, hσ⟩ : ∃ σ : V → ℤ, ∀ i, σ i = BookMatrix.s r i x := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V → ℤ, ∀ i, w i = σ i ^ 2 := ⟨_, fun _ => rfl⟩
  have σc : ∀ i, (x = i ∧ σ i = 0) ∨ (x ≠ i ∧ (σ i = 1 ∨ σ i = -1)) := by
    intro i
    by_cases h : x = i
    · left; refine ⟨h, ?_⟩; rw [hσ, ← h]; exact s_diag r x
    · right; refine ⟨h, ?_⟩
      rw [hσ]; unfold BookMatrix.s; rw [if_neg (Ne.symm h)]; split_ifs <;> norm_num
  have wv : ∀ i, w i = 1 - (if x = i then (1:ℤ) else 0) := by
    intro i
    rcases σc i with ⟨h, h0⟩ | ⟨h, h1 | h1⟩
    · rw [hw, h0, if_pos h]; norm_num
    · rw [hw, h1, if_neg h]; norm_num
    · rw [hw, h1, if_neg h]; norm_num
  have sσ : ∑ i, σ i = y := by
    rw [← hy]; unfold d; exact sum_congr rfl fun i _ => by rw [hσ, s_symm hr i x]
  have sw : ∑ i, w i = N - 1 := by
    rw [sum_congr rfl fun i _ => wv i, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ x), sum_const, card_univ,
      nsmul_eq_mul, mul_one, hN]
  have Tx : ∀ j, T e r j x = σ j + (if x = j then t else 0) := by
    intro j
    by_cases h : x = j
    · rw [if_pos h, ← h, hσ, s_diag, zero_add, ht]
    · rw [if_neg h, add_zero, hσ]; exact T_off e r (Ne.symm h)
  have Tσ : ∀ i, ∑ j, T e r i j * σ j = (∑ j, T e r i j * T e r j x) - T e r i x * t := by
    intro i
    have q : ∀ j, T e r i j * T e r j x = T e r i j * σ j + (if x = j then T e r i j * t else 0) := by
      intro j; rw [Tx j]; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => q j, sum_add_distrib, sum_ite_eq, if_pos (mem_univ x)]; ring
  have Tw : ∀ i, ∑ j, T e r i j * w j = 2 * T e r i i - e - T e r i x := by
    intro i
    have q : ∀ j, T e r i j * w j = T e r i j - (if x = j then T e r i j else 0) := by
      intro j; rw [wv j]; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => q j, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ x), T_row]
  -- the two quadratic forms, added
  have key : ∀ i j, (∑ k, T e r i k * T e r k j) * (σ i * σ j) + (∑ k, T e r i k * T e r k j) * (w i * w j) ≤
      (if i = j then w i * (2 * (N - 1 + T e r i i ^ 2 - s)) else 0) + ((s:ℤ) * (σ i * σ j) + (s:ℤ) * (w i * w j)) := by
    intro i j
    by_cases h : i = j
    · subst h
      have h1 : σ i * σ i = w i := by rw [hw]; ring
      have h2 : w i * w i = w i := by rw [wv i]; split_ifs <;> norm_num
      rw [if_pos rfl, T_sq_diag e r hr i, h1, h2, hN]; apply le_of_eq; ring
    · rw [if_neg h, zero_add]
      have nn : 0 ≤ σ i * σ j + w i * w j := by
        rcases σc i with ⟨_, hi⟩ | ⟨_, hi | hi⟩ <;> rcases σc j with ⟨_, hj⟩ | ⟨_, hj | hj⟩ <;>
          (rw [hw i, hw j, hi, hj]; norm_num)
      calc _ = (∑ k, T e r i k * T e r k j) * (σ i * σ j + w i * w j) := by ring
        _ ≤ (s:ℤ) * (σ i * σ j + w i * w j) := mul_le_mul_of_nonneg_right (ob i j h) nn
        _ = _ := by ring
  have S := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => key i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at S
  rw [dbl (s:ℤ) σ, dbl (s:ℤ) w, ← sq_expand (T e r) (T_symm e hr) σ, ← sq_expand (T e r) (T_symm e hr) w, sσ, sw] at S
  simp only [Tσ, Tw] at S
  -- red neighbours of `x` from below
  have L1 : ∀ i, (if x = i then 2 * (N - 1) ^ 2 else 0) + (1 + σ i - (if x = i then 1 else 0)) * (t - s) ^ 2 ≤
      2 * ((∑ j, T e r i j * T e r j x) - T e r i x * t) ^ 2 := by
    intro i
    rcases σc i with ⟨h, h0⟩ | ⟨h, h1 | h1⟩
    · rw [if_pos h, if_pos h, h0, ← h, T_sq_diag e r hr x, ht, hN]; apply le_of_eq; ring
    · have ix : T e r i x = 1 := by rw [T_off e r (Ne.symm h), ← hσ, h1]
      have q := ob i x (Ne.symm h)
      rw [if_neg h, if_neg h, h1, ix]
      nlinarith [mul_nonneg (sub_nonneg.2 q) (show 0 ≤ 2 * t - (∑ j, T e r i j * T e r j x) - s by linarith)]
    · rw [if_neg h, if_neg h, h1]
      nlinarith [sq_nonneg ((∑ j, T e r i j * T e r j x) - T e r i x * t)]
  have SL := sum_le_sum fun i (_ : i ∈ univ) => L1 i
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ x), ← sum_mul, ← mul_sum] at SL
  have su : ∑ i, (1 + σ i - (if x = i then (1:ℤ) else 0)) = N - 1 + y := by
    rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, if_pos (mem_univ x), sum_const, card_univ, nsmul_eq_mul, mul_one,
      sσ, hN]; ring
  rw [su] at SL
  -- the all-ones vector, and the completion of squares
  have C1 : ∀ i, w i * (2 * (N - 1 + T e r i i ^ 2 - s)) - (2 * T e r i i - e - T e r i x) ^ 2 ≤
      -(if x = i then y ^ 2 else 0) + (2 * (N - 1) - 2 * s + e ^ 2 + 1) * w i + (2 * e) * σ i := by
    intro i
    rcases σc i with ⟨h, h0⟩ | ⟨h, h1 | h1⟩
    · rw [if_pos h, wv i, if_pos h, h0, ← h, ht, ty]; apply le_of_eq; ring
    · have ix : T e r i x = 1 := by rw [T_off e r (Ne.symm h), ← hσ, h1]
      rw [if_neg h, wv i, if_neg h, h1, ix]
      nlinarith [sq_nonneg (T e r i i - e - 1)]
    · have ix : T e r i x = -1 := by rw [T_off e r (Ne.symm h), ← hσ, h1]
      rw [if_neg h, wv i, if_neg h, h1, ix]
      nlinarith [sq_nonneg (T e r i i - e + 1)]
  have SC := sum_le_sum fun i (_ : i ∈ univ) => C1 i
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_neg_distrib, sum_ite_eq, if_pos (mem_univ x), ← mul_sum,
    ← mul_sum, sw, sσ] at SC
  linarith [S, SL, SC]

/-- The scalar step: from the neighbour inequality to `t² ≤ 6M`. -/
theorem six_arith (N s y e t : ℤ) (N2 : 2 ≤ N) (s0 : 0 ≤ s) (sN : s ≤ N) (y0 : 0 ≤ y) (yN : y ≤ N - 1) (ty : t = y + e)
    (eM : e ^ 2 ≤ (s + 1) * N)
    (H : s ≤ t → (N - 1 + y) * (t - s) ^ 2 ≤ 2 * (N - 1 + y) * ((s + 1) * N) + 2 * N * ((s + 1) * N)) :
    t ^ 2 ≤ 6 * ((s + 1) * N) := by
  generalize hM : (s + 1) * N = M at *
  have N0 : 0 ≤ N := by linarith
  have M0 : 0 ≤ M := (sq_nonneg e).trans eM
  have sN0 : 0 ≤ s * N := mul_nonneg s0 N0
  have ssN : s * s ≤ s * N := mul_le_mul_of_nonneg_left sN s0
  by_cases hy : y ^ 2 ≤ 2 * M
  · rw [ty]; nlinarith [sq_nonneg (y - e)]
  · push Not at hy
    by_cases hts : s ≤ t
    · have h1 := H hts
      have c1 : s + 1 ≤ y := by
        by_contra hc
        push Not at hc
        have a1 : y * y ≤ y * s := mul_le_mul_of_nonneg_left (by linarith) y0
        have a2 : y * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) s0
        nlinarith
      obtain ⟨p, hp⟩ : ∃ p : ℤ, p = y - 1 := ⟨_, rfl⟩
      have p0 : 0 ≤ p := by linarith
      have pN : p ≤ N := by linarith
      have yp : y = p + 1 := by linarith
      -- (ii) 2 N² s² ≤ M p²
      have b1 : y * s ≤ (s + 1) * p := by rw [yp]; nlinarith
      have b2 : (y * s) ^ 2 ≤ ((s + 1) * p) ^ 2 := pow_le_pow_left₀ (mul_nonneg y0 s0) b1 2
      have b3 : 2 * M * s ^ 2 ≤ y ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hy.le (sq_nonneg s)
      have b4 : (s + 1) * (2 * N * s ^ 2) ≤ (s + 1) * ((s + 1) * p ^ 2) := by rw [← hM] at b3; nlinarith
      have b5 : 2 * N * s ^ 2 ≤ (s + 1) * p ^ 2 := le_of_mul_le_mul_left b4 (by linarith)
      have ii : 2 * N ^ 2 * s ^ 2 ≤ M * p ^ 2 := by
        have := mul_le_mul_of_nonneg_left b5 N0
        rw [← hM]; nlinarith
      -- (iii) 10 t² ≤ 35 s² + 14 (t - s)²
      have iii : 10 * t ^ 2 ≤ 35 * s ^ 2 + 14 * (t - s) ^ 2 := by nlinarith [sq_nonneg (7 * s - 2 * t)]
      obtain ⟨P, hP⟩ : ∃ P : ℤ, P = N + p := ⟨_, rfl⟩
      have hP' : N - 1 + y = P := by rw [hP, yp]; ring
      rw [hP'] at h1
      have P0 : 0 < P := by rw [hP]; linarith
      have Np : 0 ≤ N * p := mul_nonneg N0 p0
      have q0 : 0 ≤ (N - p) * (6 * N ^ 2 + 70 * N * p + 35 * p ^ 2) + 2 * N ^ 3 :=
        add_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg N, sq_nonneg p]))
          (mul_nonneg (by norm_num) (pow_nonneg N0 3))
      have X4 : M * (35 * P * p ^ 2 + 56 * N ^ 2 * P + 56 * N ^ 3) ≤ M * (120 * N ^ 2 * P) :=
        mul_le_mul_of_nonneg_left (by rw [hP]; nlinarith [q0]) M0
      have N2P : 0 ≤ 2 * N ^ 2 * P := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg N)) P0.le
      have hA := mul_le_mul_of_nonneg_left iii N2P
      have hB := mul_le_mul_of_nonneg_left ii (show 0 ≤ 35 * P by linarith)
      have hC := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 28 * N ^ 2 by positivity)
      have fin : (20 * N ^ 2 * P) * t ^ 2 ≤ (20 * N ^ 2 * P) * (6 * M) := by linarith [hA, hB, hC, X4]
      exact le_of_mul_le_mul_left fin (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) P0)
    · push Not at hts
      rcases lt_or_ge t 0 with t0 | t0
      · have : t ^ 2 ≤ e ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ t - e by linarith) (show 0 ≤ -(e + t) by linarith)]
        linarith
      · have : t ^ 2 ≤ s * s := by nlinarith [mul_nonneg (show 0 ≤ s - t by linarith) (show 0 ≤ s + t by linarith)]
        rw [← hM]; nlinarith

/-- A point with at least as many red as blue neighbours. -/
theorem degree_pos_sharp (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V)
    (x : V) (y0 : 0 ≤ d r x) :
    T ((b:ℤ) - a) r x x ^ 2 ≤ 6 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) := by
  have s0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have sN' : (s:ℤ) ≤ Fintype.card V := by exact_mod_cast sN
  have N2 : (2:ℤ) ≤ Fintype.card V := by exact_mod_cast two
  have yN : d r x ≤ (Fintype.card V : ℤ) - 1 := by
    have h1 := deg_add r x
    have h2 := deg_sub r x
    have h3 : (0:ℤ) ≤ deg false r x := Nat.cast_nonneg _
    linarith
  refine six_arith (Fintype.card V : ℤ) s (d r x) ((b:ℤ) - a) _ N2 s0 sN' y0 yN (T_diag _ r x) sm fun hts => ?_
  have core := neighbours_core a b s r hr av lev x hts
  generalize (Fintype.card V : ℤ) = N at *
  generalize (b:ℤ) - a = e at *
  generalize d r x = y at *
  refine core.trans ?_
  have N0 : 0 ≤ N := by linarith
  have e1 : N * e ^ 2 ≤ N * (((s:ℤ) + 1) * N) := mul_le_mul_of_nonneg_left sm N0
  have e2 : (s:ℤ) * y ≤ ((s:ℤ) + 1) * N := by nlinarith [mul_nonneg s0 (show 0 ≤ N - y by linarith)]
  have e3 : y * ((s:ℤ) * y) ≤ y * (((s:ℤ) + 1) * N) := mul_le_mul_of_nonneg_left e2 y0
  have e4 : 0 ≤ (s:ℤ) * (N - 1) := mul_nonneg s0 (by linarith)
  nlinarith [sq_nonneg (y - e)]

/-- **Every point is balanced.** `Tₓₓ² ≤ 6 (s+1) N`. -/
theorem degrees_sharp (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) (x : V) :
    T ((b:ℤ) - a) r x x ^ 2 ≤ 6 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) := by
  rcases le_total 0 (d r x) with y0 | y0
  · exact degree_pos_sharp a b s r hr av lev two sN sm x y0
  · have sw : T ((a:ℤ) - b) (fun x y => !r x y) x x = -T ((b:ℤ) - a) r x x := by
      rw [show (a:ℤ) - b = -((b:ℤ) - a) by ring]; exact T_swap _ r x x
    have dsw : d (fun x y => !r x y) x = -d r x := by
      have h := sw
      rw [T_diag, T_diag] at h; linarith
    have sm' : ((a:ℤ) - b) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V := by nlinarith
    have q := degree_pos_sharp b a s (fun x y => !r x y) (fun i j => by show (!r i j) = (!r j i); rw [hr i j]) (Avoids_swap av) (by omega) two sN sm' x
      (by rw [dsw]; linarith)
    rw [sw] at q; simpa using q

/-- **Order theorem, explicit constants.** `|Tv|² ≤ 14 (s+1) N |v|²`. -/
theorem order_sharp (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V) (v : V → ℝ) :
    ∑ i, (∑ j, (T ((b:ℤ) - a) r i j : ℝ) * v j) ^ 2 ≤ 14 * (((s:ℝ) + 1) * (Fintype.card V : ℝ)) * ∑ i, v i ^ 2 := by
  refine (spread_stable a b s r hr av lev v).trans ?_
  have cs : (∑ i, |v i|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, v i ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ)) (fun i => |v i|)
    simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] using this
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have V0 : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have n0 : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have D : ∑ i, ((Fintype.card V : ℝ) - 1 + (T ((b:ℤ) - a) r i i : ℝ) ^ 2) * v i ^ 2 ≤
      ((Fintype.card V : ℝ) + 6 * (((s:ℝ) + 1) * (Fintype.card V : ℝ))) * ∑ i, v i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have g : (T ((b:ℤ) - a) r i i : ℝ) ^ 2 ≤ 6 * (((s:ℝ) + 1) * (Fintype.card V : ℝ)) := by
      exact_mod_cast degrees_sharp a b s r hr av lev two sN sm i
    linarith
  have E := mul_le_mul_of_nonneg_left cs s0
  nlinarith [mul_nonneg (mul_nonneg s0 n0) V0]

/-- **Discrepancy, explicit constants.** Between two disjoint sets: `(red - blue)² ≤ 7 (s+1) N |X| |Y|`. -/
theorem discrepancy_sharp (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (lev : 2 * (a + b) ≤ Fintype.card V + s)
    (two : 2 ≤ Fintype.card V) (sN : s ≤ Fintype.card V) (sm : ((b:ℤ) - a) ^ 2 ≤ ((s:ℤ) + 1) * Fintype.card V)
    (X Y : Finset V) (dj : Disjoint X Y) :
    (∑ x ∈ X, ∑ y ∈ Y, BookMatrix.s r x y) ^ 2 ≤ 7 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * (X.card * Y.card) := by
  have dg := degrees_sharp a b s r hr av lev two sN sm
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
      ((Fintype.card V : ℤ) + 6 * (((s:ℤ) + 1) * (Fintype.card V : ℤ))) * Y.card := by
    have : ∀ i, (∑ k, T e r i k * T e r k i) * u i ^ 2 ≤
        if i ∈ Y then (Fintype.card V : ℤ) + 6 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) else 0 := by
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
  have H : ∑ x ∈ X, (∑ w, T e r x w * u w) ^ 2 ≤ 7 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * Y.card := by
    refine F.trans (C.trans ?_)
    nlinarith
  rw [h1]
  refine E.trans ?_
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  calc (X.card : ℤ) * _ ≤ X.card * (7 * (((s:ℤ) + 1) * (Fintype.card V : ℤ)) * Y.card) := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    _ = _ := by ring

end BookMatrix

#print axioms BookMatrix.neighbours_core
#print axioms BookMatrix.degrees_sharp
#print axioms BookMatrix.order_sharp
#print axioms BookMatrix.discrepancy_sharp
