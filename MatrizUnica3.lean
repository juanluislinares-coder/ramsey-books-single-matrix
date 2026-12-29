import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # One matrix for book Ramsey colorings -/
namespace BookMatrix

/-- Common neighbors of color `c` of `x` and `y`. -/
def pagesOf {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = c ∧ r y z = c)).card

/-- Common red neighbors of `x` and `y`: the pages of the red book on the edge `xy`. -/
abbrev redPages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf true r x y

/-- Common blue neighbors of `x` and `y`. -/
abbrev bluePages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf false r x y


variable {V : Type} [Fintype V] [DecidableEq V]

/-- The signed adjacency matrix: `1` red, `-1` blue, `0` on the diagonal. -/
def s (r : V → V → Bool) (i j : V) : ℤ := if i = j then 0 else if r i j then 1 else -1

/-- Red degree minus blue degree. -/
def d (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

/-- The inner product of two rows of the signed matrix. -/
def G (r : V → V → Bool) (i j : V) : ℤ := ∑ k, s r i k * s r j k

omit [Fintype V] in
theorem s_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : s r i j = s r j i := by
  unfold s
  by_cases a : i = j
  · simp [a]
  simp [hr i j, a, Ne.symm a]

/-- The pages of an edge in terms of the signed matrix. -/
theorem pages (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
    (Fintype.card V : ℤ) - 4 + s r i j * (d r i + d r j) + G r i j := by
  have H : 4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
      ∑ k, ((1:ℤ) - (if k = i then 2 else 0) - (if k = j then 2 else 0)
       + s r i j * (s r i k + s r j k) + s r i k * s r j k) := by
    unfold redPages bluePages pagesOf
    rw [card_filter, card_filter]
    push_cast
    cases e : r i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _
    all_goals
      by_cases a : k = i
      · subst k
        simp [s, h, h.symm, hr j i, e]
      by_cases b : k = j
      · subst k
        simp [s, h, h.symm, e]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, h, a, b, Ne.symm a, Ne.symm b, e, u, v]
  rw [H, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← Finset.mul_sum, sum_add_distrib]
  simp [d, G]
  ring

/-- An integral matrix `H` with `H² = c·I`: the square of its trace is `c` times the square of an integer
    with the parity of the order. -/
theorem trace_sq {W : Type} [Fintype W] [DecidableEq W] (H : Matrix W W ℤ) (c : ℤ) (hc : 0 < c)
    (sq : H * H = c • (1 : Matrix W W ℤ)) : ∃ q : ℤ, H.trace ^ 2 = (2 * q - Fintype.card W) ^ 2 * c := by
  let w : ℝ := Real.sqrt c
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have w0 : w ≠ 0 := (Real.sqrt_pos.2 cr).ne'
  have ww : w * w = c := Real.mul_self_sqrt cr.le
  let R : Matrix W W ℝ := H.map (Int.castRingHom ℝ)
  have RR : R * R = (c : ℝ) • (1 : Matrix W W ℝ) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun sq i) j)
    rw [Matrix.mul_apply] at h ⊢
    push_cast at h
    simp only [R, Matrix.map_apply, Int.coe_castRingHom]
    rw [h]
    by_cases ij : i = j <;> simp [ij]
  let P : Matrix W W ℝ := (1/2 : ℝ) • ((1 : Matrix W W ℝ) + w⁻¹ • R)
  have PP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, RR]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← ww]
    field_simp
    ring
  have idem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, PP]
  have pr := (LinearMap.isProj_range_iff_isIdempotentElem _).2 idem
  have tr := pr.trace
  rw [Matrix.trace_toLin'_eq] at tr
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  set q := Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) with hq
  have t1 : P.trace = (1/2) * (Fintype.card W + w⁻¹ * R.trace) := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  have t2 : R.trace = (H.trace : ℝ) := by
    simp [R, Matrix.trace, Matrix.diag]
  rw [t1, t2] at tr
  have t3 : (H.trace : ℝ) = (2 * q - Fintype.card W) * w := by
    field_simp at tr
    linarith
  have : ((H.trace ^ 2 : ℤ) : ℝ) = (((2 * (q:ℤ) - Fintype.card W) ^ 2 * c : ℤ) : ℝ) := by
    push_cast
    rw [t3, ← ww]
    ring
  exact_mod_cast this

/-- Bordering a regular rigid coloring: `S + w·I` with a row and a column of ones and the corner `-(e + w)`. -/
theorem border (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (e w N : ℤ) (hN : (Fintype.card V : ℤ) = N)
    (reg : ∀ i, d r i = e) (rows : ∀ i j, G r i j = (if i = j then N else 0) - 1 - 2 * w * s r i j)
    (hc : (e + w) ^ 2 = w ^ 2) (c0 : 0 < N + w ^ 2) :
    ∃ q : ℤ, (N * w - (e + w)) ^ 2 = (2 * q - (N + 1)) ^ 2 * (N + w ^ 2) := by
  let H : Matrix (Option V) (Option V) ℤ := fun a b => match a, b with
    | none, none => -(e + w)
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => s r i j + if i = j then w else 0
  have row (i : V) : ∑ j, s r i j = e := reg i
  have HH : H * H = (N + w ^ 2) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [H, mul_one, sum_const, card_univ, nsmul_eq_mul, hN, ↓reduceIte, smul_eq_mul]
      linarith
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [sum_congr rfl (fun k _ => s_symm hr k j), row j]
      ring
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [row i]
      ring
    · have t (k : V) : (s r i k + if i = k then w else 0) * (s r k j + if k = j then w else 0)
          = s r i k * s r j k + (if i = k then w * s r k j else 0) + (if k = j then w * s r i k else 0)
            + (if i = k then (if k = j then w * w else 0) else 0) := by
        rw [s_symm hr j k]
        split_ifs <;> ring
      simp only [H, one_mul]
      rw [sum_congr rfl (fun k _ => t k)]
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, Option.some.injEq, smul_eq_mul]
      rw [show (∑ k, s r i k * s r j k) = G r i j from rfl, rows i j]
      split_ifs <;> ring
  obtain ⟨q, hq⟩ := trace_sq H (N + w ^ 2) c0 HH
  refine ⟨q, ?_⟩
  have tr : H.trace = N * w - (e + w) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, H, s, ↓reduceIte, zero_add, sum_const, card_univ,
      nsmul_eq_mul, hN]
    ring
  rw [tr, Fintype.card_option] at hq
  push_cast at hq
  rw [hN] at hq
  exact hq


/-! ## One matrix for every coloring -/

/-- The matrix `T = S + diag(red degree - blue degree) + e·I`, with `e = b - a`. -/
def T (e : ℤ) (r : V → V → Bool) (i j : V) : ℤ := s r i j + if i = j then d r i + e else 0

/-- No red `B_a` and no blue `B_b`. -/
def Avoids (a b : ℕ) (r : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (r x y = true → redPages r x y < a) ∧ (r x y = false → bluePages r x y < b)

/-- Every edge has exactly the largest number of pages allowed. -/
def Perfect (a b : ℕ) (r : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (r x y = true → redPages r x y + 1 = a) ∧ (r x y = false → bluePages r x y + 1 = b)

omit [Fintype V] in
theorem s_diag (r : V → V → Bool) (i : V) : s r i i = 0 := by simp [s]

omit [Fintype V] in
theorem s_sq (r : V → V → Bool) {i j : V} (h : i ≠ j) : s r i j * s r i j = 1 := by
  unfold s; rw [if_neg h]; split_ifs <;> norm_num

theorem T_off (e : ℤ) (r : V → V → Bool) {i j : V} (h : i ≠ j) : T e r i j = s r i j := by simp [T, h]

theorem T_diag (e : ℤ) (r : V → V → Bool) (i : V) : T e r i i = d r i + e := by simp [T, s_diag]

theorem T_symm (e : ℤ) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : T e r i j = T e r j i := by
  by_cases h : i = j
  · rw [h]
  · rw [T_off e r h, T_off e r (Ne.symm h), s_symm hr]

/-- Row sums: `T·1 = 2·diag(T) - e·1`. -/
theorem T_row (e : ℤ) (r : V → V → Bool) (i : V) : ∑ j, T e r i j = 2 * T e r i i - e := by
  rw [T_diag]; simp only [T, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [show ∑ j, s r i j = d r i from rfl]; ring

/-- The square of `T` away from the diagonal, for any coloring. -/
theorem T_sq (e : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    ∑ k, T e r i k * T e r k j = G r i j + s r i j * (d r i + d r j + 2 * e) := by
  have t (k : V) : T e r i k * T e r k j = s r i k * s r j k + (if i = k then s r k j * (d r i + e) else 0)
      + (if k = j then s r i k * (d r k + e) else 0) := by
    unfold T
    rw [s_symm hr j k]
    by_cases a : i = k
    · subst a; simp [h, s_diag]; ring
    · by_cases b : k = j
      · subst b; simp [a, s_diag]
      · simp [a, b]
  rw [sum_congr rfl (fun k _ => t k)]
  simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [show (∑ k, s r i k * s r j k) = G r i j from rfl]; ring

theorem T_sq_diag (e : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) :
    ∑ k, T e r i k * T e r k i = (Fintype.card V : ℤ) - 1 + T e r i i ^ 2 := by
  have t (k : V) : T e r i k * T e r k i = 1 + if i = k then T e r i i ^ 2 - 1 else 0 := by
    by_cases a : i = k
    · subst a; simp; ring
    · rw [T_symm e hr k i, T_off e r a, s_sq r a]; simp [a]
  rw [sum_congr rfl (fun k _ => t k), sum_add_distrib, sum_ite_eq]
  simp; ring

/-- **The identity.** `(T²)ᵢⱼ = 2(a+b) - N - 4·(missing pages of ij)`. -/
theorem gram (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j = 2 * ((a:ℤ) + b) - Fintype.card V
      - 4 * (if r i j then (a:ℤ) - 1 - redPages r i j else (b:ℤ) - 1 - bluePages r i j) := by
  have p := pages r hr i j h
  rw [T_sq _ r hr i j h]
  cases u : r i j <;> simp only [u, s, h, Bool.false_eq_true, ↓reduceIte] at p ⊢ <;> linarith

/-- **Lemma.** For any coloring of any number of points: no red `B_a` and no blue `B_b` iff
    `(T²)ᵢⱼ ≤ 2(a+b) - N` for all `i ≠ j`. -/
theorem criterion (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    Avoids a b r ↔ ∀ i j, i ≠ j →
      ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j ≤ 2 * ((a:ℤ) + b) - Fintype.card V := by
  unfold Avoids
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun h => ?_
  rw [gram a b r hr i j h]
  cases u : r i j <;> simp <;> omega

/-- Every symmetric integer matrix with entries `±1` off the diagonal and `M·1 = 2·diag(M) - e·1` is the `T` of a coloring. -/
theorem from_matrix (e : ℤ) (M : V → V → ℤ) (sy : ∀ i j, M i j = M j i) (pm : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1)
    (row : ∀ i, ∑ j, M i j = 2 * M i i - e) :
    ∃ r : V → V → Bool, (∀ i j, r i j = r j i) ∧ ∀ i j, T e r i j = M i j := by
  refine ⟨fun i j => decide (M i j = 1), fun i j => by simp only [sy i j], ?_⟩
  have off (i j : V) (h : i ≠ j) : s (fun i j => decide (M i j = 1)) i j = M i j := by
    unfold s; rw [if_neg h]
    rcases pm i j h with u | u <;> simp [u]
  intro i j
  by_cases h : i = j
  · subst h
    rw [T_diag]
    have q : d (fun i j => decide (M i j = 1)) i = ∑ j, M i j - M i i := by
      unfold d
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => M i j) (mem_univ i), s_diag,
        sum_congr rfl (fun k hk => off i k (ne_of_mem_erase hk).symm)]
      ring
    rw [q, row i]; ring
  · rw [T_off _ _ h, off i j h]

/-- **Lemma.** With `N = 2(a+b) + c` points, a coloring without the books needs `3(c-1)(N-1) ≤ (b-a)²`. -/
theorem wall (a b : ℕ) (c : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (pos : 0 < Fintype.card V) :
    3 * ((c - 1) * ((Fintype.card V : ℤ) - 1)) ≤ ((b:ℤ) - a) ^ 2 := by
  set e : ℤ := (b:ℤ) - a with he
  set N : ℤ := (Fintype.card V : ℤ) with hNN
  have cr := (criterion a b r hr).1 av
  have tot : ∑ i, ∑ j, ∑ k, T e r i k * T e r k j = ∑ k, (2 * T e r k k - e) ^ 2 := by
    have : ∀ i, ∑ j, ∑ k, T e r i k * T e r k j = ∑ k, T e r i k * (2 * T e r k k - e) := by
      intro i; rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← mul_sum, T_row]
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, sum_congr rfl fun i _ => T_symm e hr i k, T_row]; ring
  have rowle (i : V) : ∑ j, ∑ k, T e r i k * T e r k j ≤ (N - 1 + T e r i i ^ 2) - c * (N - 1) := by
    rw [← add_sum_erase _ _ (mem_univ i), T_sq_diag e r hr i]
    have h1 : ∑ j ∈ univ.erase i, ∑ k, T e r i k * T e r k j ≤ ∑ _j ∈ univ.erase i, (-c) := by
      refine sum_le_sum fun j hj => ?_
      have := cr i j (ne_of_mem_erase hj).symm
      rw [← hNN] at this; linarith
    have h2 : ∑ _j ∈ univ.erase i, (-c) = -(c * (N - 1)) := by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub pos]; push_cast; rw [← hNN]; ring
    linarith
  have le := sum_le_sum fun i (_ : i ∈ univ) => rowle i
  rw [tot] at le
  have le2 : ∑ _k : V, ((c - 1) * (N - 1) * 3 - e ^ 2) ≤ 0 := by
    have : ∑ k : V, (3 * (2 * T e r k k - e) ^ 2 - 3 * ((N - 1 + T e r k k ^ 2) - c * (N - 1))) ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; linarith
    refine le_trans (sum_le_sum fun k _ => ?_) this
    nlinarith [sq_nonneg (3 * T e r k k - 2 * e)]
  rw [sum_const, card_univ, nsmul_eq_mul] at le2
  have p : (0:ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast pos
  nlinarith

/-! ## Perfect colorings -/

/-- A perfect coloring: `(T²)ᵢⱼ` is the constant `-c`, with `c = N - 2(a+b)`. -/
theorem perfect_sq (a b : ℕ) (c : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (i j : V) (h : i ≠ j) :
    ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j = -c := by
  rw [gram a b r hr i j h]
  have q := pf i j h
  cases u : r i j
  · have := q.2 u; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast [← this]; rw [hN]; push_cast [← this]; ring
  · have := q.1 u; simp only [↓reduceIte]; push_cast [← this]; rw [hN]; push_cast [← this]; ring

/-- **Lemma.** In a perfect coloring two different diagonal values satisfy `Tᵢⱼ (Tᵢᵢ + Tⱼⱼ) = -2c`. -/
theorem two_values (a b : ℕ) (c : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (i j : V)
    (ne : T ((b:ℤ) - a) r i i ≠ T ((b:ℤ) - a) r j j) :
    T ((b:ℤ) - a) r i j * (T ((b:ℤ) - a) r i i + T ((b:ℤ) - a) r j j) = -2 * c := by
  set e : ℤ := (b:ℤ) - a
  have h : i ≠ j := fun h => ne (by rw [h])
  have sq (x y : V) : ∑ k, T e r x k * T e r k y = -c + if x = y then (Fintype.card V : ℤ) - 1 + T e r x x ^ 2 + c else 0 := by
    by_cases q : x = y
    · subst q; rw [T_sq_diag e r hr]; simp
    · rw [perfect_sq a b c r hr pf hN x y q]; simp [q]
  -- (T·T)·T = T·(T·T)
  have as : ∑ l, (∑ k, T e r i k * T e r k l) * T e r l j = ∑ k, T e r i k * ∑ l, T e r k l * T e r l j := by
    simp only [sum_mul, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [sq, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ,
    ↓reduceIte, ← mul_sum, ← sum_mul] at as
  rw [T_row, sum_congr rfl fun l _ => T_symm e hr l j, T_row] at as
  have : (T e r i i - T e r j j) * (T e r i j * (T e r i i + T e r j j) + 2 * c) = 0 := by linear_combination as
  rcases mul_eq_zero.1 this with q | q
  · exact absurd (by linarith) ne
  · linarith

/-- **Lemma.** Above `2(a+b)` points every perfect coloring is regular. -/
theorem regular_above (a b : ℕ) (c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r) (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (x z : V) :
    d r x = d r z := by
  by_contra hd
  set e : ℤ := (b:ℤ) - a with he
  have dv (i : V) : T e r i i = d r i + e := T_diag e r i
  have ne : T e r x x ≠ T e r z z := by rw [dv, dv]; intro q; exact hd (by linarith)
  have xz : x ≠ z := fun q => hd (by rw [q])
  have tv := two_values a b c r hr pf hN
  have pm (i j : V) (h : i ≠ j) : T e r i j = 1 ∨ T e r i j = -1 := by
    rw [T_off e r h]; unfold s; rw [if_neg h]; split_ifs <;> simp
  have key (w : V) : T e r x w * T e r w z = T e r x z * (T e r x w + T e r w z) - 1 := by
    by_cases w1 : w = x
    · subst w1; rcases pm w z xz with q | q <;> rw [q] <;> ring
    by_cases w2 : w = z
    · subst w2; rcases pm x w xz with q | q <;> rw [q] <;> ring
    have A := tv x z ne
    have p1 := pm x z xz
    have p2 := pm x w (Ne.symm w1)
    have p3 := pm w z w2
    by_cases q1 : T e r x x = T e r w w
    · have B := tv w z (by rw [← q1]; exact ne)
      rw [← q1] at B
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
        first | (norm_num; done) | (exfalso; change T e r x z * _ = _ at A; change T e r w z * _ = _ at B; rw [p1] at A; rw [p3] at B; linarith)
    · have B := tv x w q1
      by_cases q2 : T e r w w = T e r z z
      · rw [q2] at B
        rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
          first | (norm_num; done) | (exfalso; change T e r x z * _ = _ at A; change T e r x w * _ = _ at B; rw [p1] at A; rw [p2] at B; linarith)
      · have C := tv w z q2
        change T e r x z * _ = _ at A; change T e r x w * _ = _ at B; change T e r w z * _ = _ at C
        rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
          first | (norm_num; done) | (exfalso; rw [p1] at A; rw [p2] at B; rw [p3] at C; exact ne (by linarith))
  have S := perfect_sq a b c r hr pf hN x z xz
  change ∑ k, T e r x k * T e r k z = -c at S
  rw [sum_congr rfl fun w _ => key w, sum_sub_distrib, ← mul_sum, sum_add_distrib, T_row,
    sum_congr rfl fun l _ => T_symm e hr l z, T_row] at S
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at S
  have A := tv x z ne
  change T e r x z * _ = _ at A
  have a1 : (1:ℤ) ≤ a := by exact_mod_cast ha
  have a2 : (a:ℤ) ≤ b := by exact_mod_cast hab
  rcases pm x z xz with q | q <;> rw [q] at S A <;> linarith

/-- The parameters of a perfect coloring above `2(a+b)`: `(c-1)(N-1) = (e-t)(3t-e)`, where `t = red - blue + e`. -/
theorem parameters (a b : ℕ) (c t : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (reg : ∀ i, T ((b:ℤ) - a) r i i = t) [Nonempty V] :
    (c - 1) * ((Fintype.card V : ℤ) - 1) = ((b:ℤ) - a - t) * (3 * t - ((b:ℤ) - a)) := by
  set e : ℤ := (b:ℤ) - a
  obtain ⟨i⟩ := ‹Nonempty V›
  have h1 : ∑ j, ∑ k, T e r i k * T e r k j = (2 * t - e) * (2 * t - e) := by
    rw [sum_comm, sum_congr rfl fun k _ => by rw [← mul_sum, T_row, reg k], ← sum_mul, T_row, reg i]
  have h2 : ∑ j, ∑ k, T e r i k * T e r k j = ((Fintype.card V : ℤ) - 1 + t ^ 2) - c * ((Fintype.card V : ℤ) - 1) := by
    rw [← add_sum_erase _ _ (mem_univ i), T_sq_diag e r hr i, reg i,
      sum_congr rfl fun j hj => perfect_sq a b c r hr pf hN i j (ne_of_mem_erase hj).symm, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
    push_cast; ring
  linarith

/-- **Lemma.** With exactly `2(a+b)` points a perfect coloring is the same as `T² = (N-1+t²)·I`: symmetric conference
    matrices are the case `t = 0` and symmetric Hadamard matrices the case `t = ±1`. -/
theorem perfect_level (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b)) (o : V) (i j : V) :
    ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j =
      if i = j then (Fintype.card V : ℤ) - 1 + T ((b:ℤ) - a) r o o ^ 2 else 0 := by
  have hN' : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + 0 := by rw [hN]; ring
  by_cases h : i = j
  · subst h
    rw [T_sq_diag _ r hr, if_pos rfl]
    by_cases q : T ((b:ℤ) - a) r i i = T ((b:ℤ) - a) r o o
    · rw [q]
    · have B := two_values a b 0 r hr pf hN' i o q
      have io : i ≠ o := fun w => q (by rw [w])
      have nz : T ((b:ℤ) - a) r i o ≠ 0 := by
        rw [T_off _ r io]; unfold s; rw [if_neg io]; split_ifs <;> norm_num
      have : T ((b:ℤ) - a) r i i + T ((b:ℤ) - a) r o o = 0 := by
        rcases mul_eq_zero.1 (B.trans (by ring)) with w | w
        · exact absurd w nz
        · exact w
      rw [show T ((b:ℤ) - a) r i i = - T ((b:ℤ) - a) r o o by linarith]; ring
  · rw [perfect_sq a b 0 r hr pf hN' i j h, if_neg h]; ring

/-- **Lemma.** With `2(a+b)+1` points and `b - a` other than 0 and 3, perfect colorings stop: `N ≤ (e(e²+1))²`, `e = b - a`. -/
theorem only_two_worlds (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (h3 : b ≠ a + 3) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r) (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + 1) :
    (Fintype.card V : ℤ) ≤ (((b:ℤ) - a) * (((b:ℤ) - a) ^ 2 + 1)) ^ 2 := by
  have pos : 0 < Fintype.card V := by have : (0:ℤ) < Fintype.card V := by rw [hN]; positivity
                                      exact_mod_cast this
  haveI : Nonempty V := Fintype.card_pos_iff.1 pos
  obtain ⟨o⟩ := ‹Nonempty V›
  haveI : Nonempty V := ⟨o⟩
  set e : ℤ := (b:ℤ) - a with he
  set N : ℤ := (Fintype.card V : ℤ) with hNN
  have e1 : 1 ≤ e := by omega
  have e3 : e ≠ 3 := by omega
  have rg := regular_above a b 1 ha hab.le le_rfl r hr pf hN
  set t : ℤ := d r o + e with ht
  have reg (i : V) : T e r i i = t := by rw [T_diag, rg i o]
  have pr := parameters a b 1 t r hr pf hN reg
  have alt : t = e ∨ 3 * t = e := by
    have : (e - t) * (3 * t - e) = 0 := by rw [← pr]; ring
    rcases mul_eq_zero.1 this with q | q
    · left; linarith
    · right; linarith
  have N3 : 3 ≤ N := by rw [hN]; omega
  have rows (i j : V) : G r i j = (if i = j then N else 0) - 1 - 2 * t * s r i j := by
    by_cases h : i = j
    · subst h
      have := T_sq_diag e r hr i
      simp only [s_diag, ↓reduceIte, mul_zero, sub_zero]
      unfold G
      have q (k : V) : s r i k * s r i k = 1 - if i = k then 1 else 0 := by
        by_cases w : i = k
        · subst w; simp [s_diag]
        · rw [s_sq r w]; simp [w]
      rw [sum_congr rfl fun k _ => q k, sum_sub_distrib]; simp [hNN]
    · have A := perfect_sq a b 1 r hr pf hN i j h
      change ∑ k, T e r i k * T e r k j = -1 at A
      rw [T_sq e r hr i j h, rg i o, rg j o] at A
      simp only [h, ↓reduceIte]; linear_combination A
  obtain ⟨q, hq⟩ := border r hr (d r o) t N hNN.symm (fun i => rg i o) rows
    (by rcases alt with q | q
        · have : d r o = 0 := by linarith
          rw [this]; ring
        · have : d r o = -2 * t := by linarith
          rw [this]; ring) (by positivity)
  set k : ℤ := 2 * q - (N + 1) with hk
  have t1 : 1 ≤ t := by rcases alt with w | w <;> omega
  -- `N + t²` is a perfect square
  have dv : k ^ 2 ∣ (N * t - (d r o + t)) ^ 2 := ⟨_, hq⟩
  obtain ⟨u, hu⟩ := (Int.pow_dvd_pow_iff (by norm_num)).1 dv
  have nz : N * t - (d r o + t) ≠ 0 := by
    rcases alt with w | w
    · have : d r o = 0 := by linarith
      rw [this]; nlinarith
    · have : d r o = -2 * t := by linarith
      rw [this]; nlinarith
  have k0 : k ≠ 0 := by rintro w; rw [w, zero_mul] at hu; exact nz hu
  have sq : u ^ 2 = N + t ^ 2 := by
    have : k ^ 2 * u ^ 2 = k ^ 2 * (N + t ^ 2) := by rw [← hq, hu]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 k0) this
  have te : t ≤ e := by rcases alt with w | w <;> omega
  have fin (v : ℤ) (v0 : 0 < v) (hv : u ∣ v) (vl : v ≤ e * (e ^ 2 + 1)) : N ≤ (e * (e ^ 2 + 1)) ^ 2 := by
    have a1 : |u| ≤ v := Int.le_of_dvd v0 ((abs_dvd _ _).2 hv)
    have a2 : u ^ 2 ≤ v ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have a3 : v ^ 2 ≤ (e * (e ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ v0.le vl 2
    nlinarith [sq_nonneg t]
  rcases alt with w | w
  · have y0 : d r o = 0 := by linarith
    refine fin (t * (t ^ 2 + 1)) (by positivity) ⟨t * u - k, ?_⟩ (by rw [w])
    rw [y0] at hu
    linear_combination -t * sq - hu
  · have y0 : d r o = -2 * t := by linarith
    have t2 : 2 ≤ t := by omega
    refine fin (t * (t ^ 2 - 1)) (by nlinarith) ⟨t * u - k, ?_⟩ (by nlinarith [sq_nonneg (e - t), mul_nonneg (sub_nonneg.2 te) (sq_nonneg e), mul_nonneg (sub_nonneg.2 te) (sq_nonneg t), mul_nonneg (mul_nonneg (sub_nonneg.2 te) (by linarith : (0:ℤ) ≤ e)) (by linarith : (0:ℤ) ≤ t)])
    rw [y0] at hu
    linear_combination -t * sq - hu

/-- **Lemma.** Above `2(a+b)` points a perfect coloring has a constant diagonal value `t` and constant row sum
    `2t - e`, and the excess `c = N - 2(a+b)` satisfies `(c-1)(N-1) + (2t-e)² = t²`. In particular `(c-1)(N-1) ≤ t²`. -/
theorem excess (a b : ℕ) (c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r) (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) :
    ∃ t : ℤ, (∀ i, T ((b:ℤ) - a) r i i = t) ∧
      (c - 1) * ((Fintype.card V : ℤ) - 1) + (2 * t - ((b:ℤ) - a)) ^ 2 = t ^ 2 ∧
      (c - 1) * ((Fintype.card V : ℤ) - 1) ≤ t ^ 2 := by
  have pos : 0 < Fintype.card V := by
    have : (0:ℤ) < Fintype.card V := by rw [hN]; positivity
    exact_mod_cast this
  haveI : Nonempty V := Fintype.card_pos_iff.1 pos
  obtain ⟨o⟩ := ‹Nonempty V›
  haveI : Nonempty V := ⟨o⟩
  have reg (i : V) : T ((b:ℤ) - a) r i i = d r o + ((b:ℤ) - a) := by
    rw [T_diag, regular_above a b c ha hab hc r hr pf hN i o]
  have p := parameters a b c _ r hr pf hN reg
  refine ⟨_, reg, by rw [p]; ring, ?_⟩
  rw [p]; nlinarith [sq_nonneg (2 * (d r o + ((b:ℤ) - a)) - ((b:ℤ) - a))]

/-- The degree in color `c`. -/
def deg (c : Bool) (r : V → V → Bool) (i : V) : ℕ := (univ.filter (fun j => i ≠ j ∧ r i j = c)).card

theorem deg_add (r : V → V → Bool) (i : V) : (deg true r i : ℤ) + deg false r i = Fintype.card V - 1 := by
  unfold deg
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_add_distrib]
  have e (j : V) : ((if i ≠ j ∧ r i j = true then (1:ℤ) else 0) + if i ≠ j ∧ r i j = false then 1 else 0)
      = 1 - if i = j then 1 else 0 := by
    by_cases a : i = j
    · simp [a]
    cases b : r i j <;> simp [a]
  rw [sum_congr rfl (fun j _ => e j), sum_sub_distrib]
  simp

theorem deg_sub (r : V → V → Bool) (i : V) : d r i = (deg true r i : ℤ) - deg false r i := by
  unfold deg d
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : i = j
  · simp [s, a]
  cases b : r i j <;> simp [s, a, b]

/-- With an odd number of vertices, red minus blue degree is even. -/
theorem d_even (r : V → V → Bool) (i : V) (m : ℤ) (hN : (Fintype.card V : ℤ) = 2 * m + 1) : ∃ t : ℤ, d r i = 2 * t := by
  refine ⟨deg true r i - m, ?_⟩
  have a := deg_add r i
  have b := deg_sub r i
  omega

/-- The missing pages of an edge, with sign. -/
def miss (a b : ℕ) (r : V → V → Bool) (i j : V) : ℤ :=
  if r i j then (a:ℤ) - 1 - redPages r i j else (b:ℤ) - 1 - bluePages r i j

/-- **Lemma.** For any coloring with `N = 2(a+b) + c` points and `e = b - a`,
    `N (e² - 3(c-1)(N-1)) = ∑ᵢ (3Tᵢᵢ - 2e)² + 12·(missing pages, each edge counted twice)`. -/
theorem balance (a b : ℕ) (c : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (pos : 0 < Fintype.card V) :
    (Fintype.card V : ℤ) * (((b:ℤ) - a) ^ 2 - 3 * ((c - 1) * ((Fintype.card V : ℤ) - 1))) =
      ∑ i, (3 * T ((b:ℤ) - a) r i i - 2 * ((b:ℤ) - a)) ^ 2 + 12 * ∑ i, ∑ j ∈ univ.erase i, miss a b r i j := by
  set e : ℤ := (b:ℤ) - a with he
  set N : ℤ := (Fintype.card V : ℤ) with hNN
  have tot : ∑ i, ∑ j, ∑ k, T e r i k * T e r k j = ∑ k, (2 * T e r k k - e) ^ 2 := by
    have : ∀ i, ∑ j, ∑ k, T e r i k * T e r k j = ∑ k, T e r i k * (2 * T e r k k - e) := by
      intro i; rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← mul_sum, T_row]
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, sum_congr rfl fun i _ => T_symm e hr i k, T_row]; ring
  have row (i : V) : ∑ j, ∑ k, T e r i k * T e r k j =
      (N - 1 + T e r i i ^ 2 - c * (N - 1)) - 4 * ∑ j ∈ univ.erase i, miss a b r i j := by
    rw [← add_sum_erase _ _ (mem_univ i), T_sq_diag e r hr i]
    have h1 : ∑ j ∈ univ.erase i, ∑ k, T e r i k * T e r k j = ∑ j ∈ univ.erase i, (-c - 4 * miss a b r i j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [gram a b r hr i j (ne_of_mem_erase hj).symm, ← hNN, hN]; unfold miss; ring
    have h2 : ∑ _j ∈ univ.erase i, (-c) = -(c * (N - 1)) := by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub pos]; push_cast; rw [← hNN]; ring
    rw [h1, sum_sub_distrib, h2, ← mul_sum]; ring
  rw [sum_congr rfl fun i _ => row i, sum_sub_distrib, ← mul_sum] at tot
  have key (i : V) : (3 * T e r i i - 2 * e) ^ 2 = 3 * (2 * T e r i i - e) ^ 2 - 3 * (N - 1 + T e r i i ^ 2 - c * (N - 1))
      + (e ^ 2 - 3 * ((c - 1) * (N - 1))) := by ring
  rw [sum_congr rfl fun i _ => key i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← tot, sum_const, card_univ,
    nsmul_eq_mul, ← hNN]
  ring

/-- **Lemma.** With `2(a+b)+1` points and `b - a ≤ 3`, every coloring without the two books is perfect. -/
theorem perfect_of_small (a b : ℕ) (hab : a ≤ b) (h3 : b ≤ a + 3) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (av : Avoids a b r) (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + 1) : Perfect a b r := by
  have pos : 0 < Fintype.card V := by
    have : (0:ℤ) < Fintype.card V := by rw [hN]; positivity
    exact_mod_cast this
  have B := balance a b 1 r hr hN pos
  set e : ℤ := (b:ℤ) - a with he
  have e0 : 0 ≤ e := by omega
  have e3 : e ≤ 3 := by omega
  have nn (i j : V) (h : i ≠ j) : 0 ≤ miss a b r i j := by
    have q := av i j h
    unfold miss
    cases u : r i j
    · have := q.2 u; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := q.1 u; simp only [↓reduceIte]; omega
  have big (i : V) : e ^ 2 ≤ (3 * T e r i i - 2 * e) ^ 2 := by
    obtain ⟨t, ht⟩ := d_even r i ((a:ℤ) + b) hN
    rw [T_diag, ht]
    rcases le_or_gt 0 t with w | w
    · nlinarith [mul_nonneg w e0]
    · have w1 : t ≤ -1 := by omega
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ -(3 * t) - e)]
  have s1 := sum_le_sum fun i (_ : i ∈ univ) => big i
  rw [sum_const, card_univ, nsmul_eq_mul] at s1
  have inner (i : V) : 0 ≤ ∑ j ∈ univ.erase i, miss a b r i j :=
    sum_nonneg fun j hj => nn i j (ne_of_mem_erase hj).symm
  have z : ∑ i, ∑ j ∈ univ.erase i, miss a b r i j = 0 := by
    have := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => inner i
    have B' : (Fintype.card V : ℤ) * e ^ 2 = ∑ i, (3 * T e r i i - 2 * e) ^ 2 + 12 * ∑ i, ∑ j ∈ univ.erase i, miss a b r i j := by
      rw [← B]; ring
    linarith
  intro x y h
  have z1 := (sum_eq_zero_iff_of_nonneg fun i _ => inner i).1 z x (mem_univ x)
  have z2 := (sum_eq_zero_iff_of_nonneg fun j hj => nn x j (ne_of_mem_erase hj).symm).1 z1 y (mem_erase.2 ⟨h.symm, mem_univ y⟩)
  unfold miss at z2
  constructor
  · intro u; rw [if_pos u] at z2; omega
  · intro u; rw [if_neg (by simp [u])] at z2; omega

/-- **Lemma.** For differences 1 and 2, no coloring of `2(a+b)+1` points avoids the books beyond a fixed size. -/
theorem finite_one_two (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (h2 : b ≤ a + 2) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + 1) :
    (Fintype.card V : ℤ) ≤ (((b:ℤ) - a) * (((b:ℤ) - a) ^ 2 + 1)) ^ 2 :=
  only_two_worlds a b ha hab (by omega) r hr (perfect_of_small a b hab.le (by omega) r hr av hN) hN

/-- **Lemma.** A coloring is perfect iff every off-diagonal entry of `T²` equals `2(a+b) - N`. -/
theorem perfect_iff (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    Perfect a b r ↔ ∀ i j, i ≠ j →
      ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j = 2 * ((a:ℤ) + b) - Fintype.card V := by
  constructor
  · intro pf i j h
    rw [perfect_sq a b ((Fintype.card V : ℤ) - 2 * ((a:ℤ) + b)) r hr pf (by ring) i j h]; ring
  · intro H i j h
    have g := gram a b r hr i j h
    rw [H i j h] at g
    constructor
    · intro u; rw [if_pos u] at g; omega
    · intro u; rw [if_neg (by simp [u])] at g; omega

/-- **Lemma.** A perfect coloring that is not regular has `a+2b`, `2a+b` or `2(a+b)` points. -/
theorem nonregular_orders (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (x z : V) (hd : d r x ≠ d r z) :
    (Fintype.card V : ℤ) = 2 * a + b ∨ (Fintype.card V : ℤ) = a + 2 * b ∨ (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) := by
  obtain ⟨c, hN⟩ : ∃ c : ℤ, (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c := ⟨(Fintype.card V : ℤ) - 2 * ((a:ℤ) + b), by ring⟩
  by_cases c0 : c = 0
  · right; right; rw [hN, c0]; ring
  set e : ℤ := (b:ℤ) - a with he
  have dv (i : V) : T e r i i = d r i + e := T_diag e r i
  have ne : T e r x x ≠ T e r z z := by rw [dv, dv]; intro q; exact hd (by linarith)
  have xz : x ≠ z := fun q => hd (by rw [q])
  have tv := two_values a b c r hr pf hN
  have pm (i j : V) (h : i ≠ j) : T e r i j = 1 ∨ T e r i j = -1 := by
    rw [T_off e r h]; unfold s; rw [if_neg h]; split_ifs <;> simp
  have key (w : V) : T e r x w * T e r w z = T e r x z * (T e r x w + T e r w z) - 1 := by
    rcases (by omega : c ≤ -1 ∨ 1 ≤ c) with hc | hc
    all_goals
      by_cases w1 : w = x
      · subst w1; rcases pm w z xz with q | q <;> rw [q] <;> ring
      by_cases w2 : w = z
      · subst w2; rcases pm x w xz with q | q <;> rw [q] <;> ring
      have A := tv x z ne
      have p1 := pm x z xz
      have p2 := pm x w (Ne.symm w1)
      have p3 := pm w z w2
      by_cases q1 : T e r x x = T e r w w
      · have B := tv w z (by rw [← q1]; exact ne)
        rw [← q1] at B
        rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
          first | (norm_num; done) | (exfalso; change T e r x z * _ = _ at A; change T e r w z * _ = _ at B; rw [p1] at A; rw [p3] at B; linarith)
      · have B := tv x w q1
        by_cases q2 : T e r w w = T e r z z
        · rw [q2] at B
          rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
            first | (norm_num; done) | (exfalso; change T e r x z * _ = _ at A; change T e r x w * _ = _ at B; rw [p1] at A; rw [p2] at B; linarith)
        · have C := tv w z q2
          change T e r x z * _ = _ at A; change T e r x w * _ = _ at B; change T e r w z * _ = _ at C
          rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;> rw [p1, p2, p3] <;>
            first | (norm_num; done) | (exfalso; rw [p1] at A; rw [p2] at B; rw [p3] at C; exact ne (by linarith))
  have S := perfect_sq a b c r hr pf hN x z xz
  change ∑ k, T e r x k * T e r k z = -c at S
  rw [sum_congr rfl fun w _ => key w, sum_sub_distrib, ← mul_sum, sum_add_distrib, T_row,
    sum_congr rfl fun l _ => T_symm e hr l z, T_row] at S
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at S
  have A := tv x z ne
  change T e r x z * _ = _ at A
  rcases pm x z xz with q | q
  · left; rw [q] at S A; linarith
  · right; left; rw [q] at S A; linarith

end BookMatrix

#print axioms BookMatrix.criterion
#print axioms BookMatrix.from_matrix
#print axioms BookMatrix.wall
#print axioms BookMatrix.two_values
#print axioms BookMatrix.regular_above
#print axioms BookMatrix.parameters
#print axioms BookMatrix.perfect_level
#print axioms BookMatrix.only_two_worlds
#print axioms BookMatrix.excess
#print axioms BookMatrix.balance
#print axioms BookMatrix.perfect_of_small
#print axioms BookMatrix.finite_one_two
#print axioms BookMatrix.perfect_iff
#print axioms BookMatrix.nonregular_orders
