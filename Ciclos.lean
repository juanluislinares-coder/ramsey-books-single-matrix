import Componentes

set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # The four-cycle law (TK-2404, 2026-12-29)
Colourings of `2(a+b)` points in which every point has reds minus blues equal to `a - b`, that is `T = S`. For `b = a + 1` they
are the balanced colourings of theorem 9. Missing pages are counted on the books and four-cycles are counted as four-cycles.
This single file joins `Cuadrilateros.lean` and `LibrosCuadrilateros.lean`; it needs only `Componentes.lean`. -/
namespace FourCycles
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The setting: no goodness is assumed, `U` may have negative entries. -/
structure Col (S U : V → V → ℤ) (n : ℤ) : Prop where
  symm : ∀ x z, S x z = S z x
  diag : ∀ x, S x x = 0
  sign : ∀ x z, x ≠ z → S x z = 1 ∨ S x z = -1
  usymm : ∀ x z, U x z = U z x
  udiag : ∀ x, U x x = 0
  card : (Fintype.card V : ℤ) = n
  sq : ∀ x z, ∑ y, S x y * S y z = (if x = z then n - 1 else 0) - 4 * U x z

variable {S U : V → V → ℤ} {n : ℤ}

/-- Entry of the cube. -/
theorem cube (h : Col S U n) (x z : V) :
    ∑ y, S x y * ∑ w, S y w * S w z = (n - 1) * S x z - 4 * ∑ y, S x y * U y z := by
  simp_rw [h.sq, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun y _ => by ring

/-- Rows of `U` with the same colour towards `x` as `z` has. -/
def same (S U : V → V → ℤ) (x z : V) : ℤ := ∑ y, if S x y = S x z then U y z else 0

/-- `S x z * (S U) x z`, written with `same`. -/
theorem same_eq (h : Col S U n) {x z : V} (hx : x ≠ z) (D : ℤ) (hD : ∑ y, U y z = D) :
    S x z * ∑ y, S x y * U y z = 2 * same S U x z + U x z - D := by
  have p : ∀ y, S x z * (S x y * U y z) = 2 * (if S x y = S x z then U y z else 0) + (if y = x then U y z else 0) - U y z := by
    intro y
    by_cases c : y = x
    · subst c
      have : ¬ (S y y = S y z) := by rw [h.diag]; rcases h.sign y z hx with q | q <;> rw [q] <;> decide
      rw [if_neg this, if_pos rfl, h.diag]; ring
    · rw [if_neg c]
      rcases h.sign x z hx with q | q <;> rcases h.sign x y (Ne.symm c) with r | r <;> rw [q, r] <;> norm_num <;> ring
  rw [mul_sum, sum_congr rfl fun y _ => p y, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq' univ x, if_pos (mem_univ _), hD]
  rfl

end FourCycles

namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `2(a+b)` points and reds minus blues equal to `a - b` at every point (`δ = 0`, that is `T = S`). -/
structure Level (a b : ℕ) (r : V → V → Bool) : Prop where
  symm : ∀ i j, r i j = r j i
  card : Fintype.card V = 2 * (a + b)
  level : ∀ i, d r i + ((b:ℤ) - a) = 0

variable {a b : ℕ} {r : V → V → Bool}

theorem Level.T_eq (L : Level a b r) (i j : V) : T ((b:ℤ) - a) r i j = s r i j := by
  unfold T; rw [L.level]; simp

/-- The colouring satisfies the abstract setting above. -/
theorem Level.col (L : Level a b r) : FourCycles.Col (s r) (u a b r) (Fintype.card V : ℤ) where
  symm := s_symm L.symm
  diag := s_diag r
  sign x z h := by unfold s; rw [if_neg h]; split_ifs <;> simp
  usymm := deficit_symm a b L.symm
  udiag x := by simp [u]
  card := rfl
  sq x z := by
    by_cases h : x = z
    · subst h
      have e := T_sq_diag ((b:ℤ) - a) r L.symm x
      rw [T_diag, L.level] at e
      simp_rw [L.T_eq] at e
      rw [e]; simp [u]
    · have e := gram a b r L.symm x z h
      simp_rw [L.T_eq] at e
      rw [e, if_neg h, u, if_neg h, L.card]; push_cast; ring

/-- Missing pages at a point: `4 Σ u = N - 1 - (b-a)²`. -/
theorem Level.missing (L : Level a b r) (z : V) :
    4 * ∑ y, u a b r y z = (Fintype.card V : ℤ) - 1 - ((b:ℤ) - a) ^ 2 := by
  have row : ∀ i, ∑ j, s r i j = -((b:ℤ) - a) := fun i => by have := L.level i; unfold d at this; linarith
  have A : ∑ x, ∑ y, s r x y * s r y z = ((b:ℤ) - a) ^ 2 := by
    rw [sum_comm]; simp_rw [← sum_mul]
    have : ∀ y, ∑ x, s r x y = -((b:ℤ) - a) := fun y => by rw [← row y]; exact sum_congr rfl fun x _ => s_symm L.symm x y
    simp_rw [this, ← mul_sum]
    rw [this z]; ring
  have B : ∑ x, ∑ y, s r x y * s r y z = ((Fintype.card V : ℤ) - 1) - 4 * ∑ x, u a b r x z := by
    simp_rw [L.col.sq, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
  linarith

/-- Missing pages towards `z` of the points that `x` sees with the colour of `z`, and with the other colour. -/
def sameSum (a b : ℕ) (r : V → V → Bool) (x z : V) : ℤ := ∑ y ∈ univ.filter (fun y => y ≠ x ∧ r x y = r x z), u a b r y z
def otherSum (a b : ℕ) (r : V → V → Bool) (x z : V) : ℤ := ∑ y ∈ univ.filter (fun y => y ≠ x ∧ r x y ≠ r x z), u a b r y z

theorem parts (r : V → V → Bool) (x z : V) :
    sameSum a b r x z + otherSum a b r x z + u a b r x z = ∑ y, u a b r y z := by
  unfold sameSum otherSum
  rw [← add_sum_erase univ _ (mem_univ x), ← sum_filter_add_sum_filter_not (univ.erase x) (fun y => r x y = r x z)]
  have e1 : (univ.erase x).filter (fun y => r x y = r x z) = univ.filter (fun y => y ≠ x ∧ r x y = r x z) := by ext; simp
  have e2 : (univ.erase x).filter (fun y => ¬ r x y = r x z) = univ.filter (fun y => y ≠ x ∧ r x y ≠ r x z) := by ext; simp
  rw [e1, e2]; ring

theorem same_is {x z : V} (hx : x ≠ z) :
    FourCycles.same (s r) (u a b r) x z = sameSum a b r x z := by
  unfold FourCycles.same sameSum
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases c : y = x
  · subst c
    have : ¬ (s r y y = s r y z) := by rw [s_diag]; unfold s; rw [if_neg hx]; split_ifs <;> decide
    rw [if_neg this]; simp
  · have : (s r x y = s r x z) ↔ (r x y = r x z) := by
      unfold s; rw [if_neg (Ne.symm c), if_neg hx]; cases r x y <;> cases r x z <;> simp
    simp only [this, c, ne_eq, not_false_eq_true, true_and]

/-- The four-cycles through the edge `xz`: `x - y - w - z - x` with four different points, listed as `(y, w)`. -/
def cycles (x z : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ x ∧ p.1 ≠ z ∧ p.2 ≠ x ∧ p.2 ≠ z ∧ p.1 ≠ p.2

/-- Number of blue edges of the four-cycle `x - y - w - z - x`. -/
def blues (r : V → V → Bool) (x z : V) (p : V × V) : ℕ :=
  (if r x p.1 then 0 else 1) + (if r p.1 p.2 then 0 else 1) + (if r p.2 z then 0 else 1) + (if r x z then 0 else 1)

def evenCycles (r : V → V → Bool) (x z : V) : ℕ := ((cycles x z).filter fun p => Even (blues r x z p)).card
def oddCycles (r : V → V → Bool) (x z : V) : ℕ := ((cycles x z).filter fun p => ¬ Even (blues r x z p)).card

/-- Even minus odd four-cycles is the signed sum of the products. -/
theorem even_sub_odd (r : V → V → Bool) {x z : V} (hx : x ≠ z) :
    (evenCycles r x z : ℤ) - oddCycles r x z
      = s r x z * ∑ y ∈ univ.erase z, ∑ w ∈ univ.erase x, s r x y * s r y w * s r w z := by
  have c1 : (evenCycles r x z : ℤ) - oddCycles r x z = ∑ p ∈ cycles x z, if Even (blues r x z p) then (1:ℤ) else -1 := by
    unfold evenCycles oddCycles
    rw [sum_ite, sum_const, sum_const]; simp; ring
  have c2 : ∀ p ∈ cycles x z, (if Even (blues r x z p) then (1:ℤ) else -1)
      = s r x z * (s r x p.1 * s r p.1 p.2 * s r p.2 z) := by
    rintro ⟨y, w⟩ hp
    simp only [cycles, mem_filter, mem_univ, true_and] at hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    simp only [blues, s, if_neg hx, if_neg (Ne.symm h1), if_neg h5, if_neg h4]
    have key : ∀ p q t v : Bool, (if Even ((if p then 0 else 1) + (if q then 0 else 1) + (if t then 0 else 1)
        + (if v then 0 else 1)) then (1:ℤ) else -1)
        = (if v then 1 else -1) * ((if p then 1 else -1) * (if q then 1 else -1) * (if t then 1 else -1)) := by decide
    exact key _ _ _ _
  rw [c1, sum_congr rfl c2, ← mul_sum]
  congr 1
  rw [← sum_product']
  refine sum_subset ?_ ?_
  · rintro ⟨y, w⟩ hp
    simp only [cycles, mem_filter, mem_univ, true_and] at hp
    simp [hp.2.1, hp.2.2.1]
  · rintro ⟨y, w⟩ hp hn
    simp only [mem_product, mem_erase, mem_univ, and_true] at hp
    simp only [cycles, mem_filter, mem_univ, true_and, not_and, not_not] at hn
    by_cases e1 : y = x
    · subst e1; simp [s_diag]
    by_cases e2 : w = z
    · subst e2; simp [s_diag]
    have := hn e1 hp.1 hp.2 e2; subst this; simp [s_diag]

/-- **The four-cycle law**, for every `a` and `b`: through the edge `xz`,
    odd − even `= (b-a)² - 1 + 4 u(xz) + 8 Σ {u(yz) : y seen from x with the colour of z}`. -/
theorem four_cycle_law (L : Level a b r) {x z : V} (hx : x ≠ z) :
    (oddCycles r x z : ℤ) - evenCycles r x z
      = ((b:ℤ) - a) ^ 2 - 1 + 4 * u a b r x z + 8 * sameSum a b r x z := by
  have E := even_sub_odd r hx
  have h := L.col
  have one : s r x z * s r x z = 1 := s_sq r hx
  have hD := L.missing z
  -- the walks that repeat a point
  have full : ∑ y, ∑ w, s r x y * s r y w * s r w z
      = ((Fintype.card V : ℤ) - 1) * s r x z - 4 * ∑ y, s r x y * u a b r y z := by
    rw [← FourCycles.cube h x z]
    exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
  have rowsq : ∀ x, ∑ y, s r x y * s r x y = (Fintype.card V : ℤ) - 1 := fun x => by
    have := h.sq x x; rw [if_pos rfl, h.udiag] at this
    rw [show (Fintype.card V : ℤ) - 1 = (Fintype.card V : ℤ) - 1 - 4 * 0 by ring, ← this]
    exact sum_congr rfl fun y _ => by rw [h.symm y x]
  have inner : ∀ y, ∑ w ∈ univ.erase x, s r x y * s r y w * s r w z
      = (∑ w, s r x y * s r y w * s r w z) - s r x y * s r x y * s r x z := fun y => by
    rw [← add_sum_erase univ _ (mem_univ x), h.symm y x]; ring
  have split : ∑ y ∈ univ.erase z, ∑ w ∈ univ.erase x, s r x y * s r y w * s r w z
      = (∑ y, ∑ w, s r x y * s r y w * s r w z) - ((Fintype.card V : ℤ) - 1) * s r x z
        - ((Fintype.card V : ℤ) - 1) * s r x z + s r x z := by
    have Z : ∀ f : V → ℤ, ∑ y ∈ univ.erase z, f y = (∑ y, f y) - f z := fun f => by
      rw [← add_sum_erase univ f (mem_univ z)]; ring
    rw [Z]; simp_rw [inner, sum_sub_distrib, ← sum_mul]
    rw [rowsq x]
    have q : ∑ w, s r x z * s r z w * s r w z = ((Fintype.card V : ℤ) - 1) * s r x z := by
      rw [← rowsq z, sum_mul]; exact sum_congr rfl fun w _ => by rw [h.symm w z]; ring
    rw [q, one]; ring
  have key := FourCycles.same_eq h hx _ rfl
  rw [same_is hx] at key
  rw [split, full] at E
  linear_combination (-1) * E + 4 * key + ((Fintype.card V : ℤ) - 2) * one - hD

/-- **Good colourings**: through no edge do the even four-cycles outnumber the odd ones. -/
theorem even_le_odd (L : Level a b r) (av : Avoids a b r) {x z : V} (hx : x ≠ z) :
    evenCycles r x z ≤ oddCycles r x z := by
  have nn := deficit_nonneg a b r av
  have law := four_cycle_law L hx
  have S : 0 ≤ sameSum a b r x z := sum_nonneg fun y _ => nn y z
  -- `b - a` is odd, since the number of the other points is odd
  have sq : 1 ≤ ((b:ℤ) - a) ^ 2 := by
    have : (b:ℤ) - a ≠ 0 := by
      intro e
      have hD := L.missing z
      rw [e, L.card] at hD; push_cast at hD; omega
    have := sq_nonneg ((b:ℤ) - a); have : 0 < ((b:ℤ) - a) ^ 2 := by positivity
    linarith
  have := nn x z
  omega

/-- The colouring with the colour of the single edge `xz` changed. -/
def flip (r : V → V → Bool) (x z : V) (i j : V) : Bool :=
  if (i = x ∧ j = z) ∨ (i = z ∧ j = x) then !(r i j) else r i j

/-- **Changing one edge swaps its even and odd four-cycles** (the others do not contain it). -/
theorem flip_swaps (r : V → V → Bool) {x z : V} :
    evenCycles (flip r x z) x z = oddCycles r x z := by
  unfold evenCycles oddCycles
  congr 1
  refine filter_congr ?_
  rintro ⟨y, w⟩ hp
  simp only [cycles, mem_filter, mem_univ, true_and] at hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have e1 : flip r x z x y = r x y := by unfold flip; rw [if_neg]; rintro (⟨_, h⟩ | ⟨h, h'⟩) <;> [exact h2 h; exact h1 h']
  have e2 : flip r x z y w = r y w := by unfold flip; rw [if_neg]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h1 h; exact h2 h]
  have e3 : flip r x z w z = r w z := by unfold flip; rw [if_neg]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h3 h; exact h4 h]
  have e4 : flip r x z x z = !(r x z) := by unfold flip; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
  simp only [blues, e1, e2, e3, e4]
  cases r x y <;> cases r y w <;> cases r w z <;> cases r x z <;> decide

/-- **A solved colouring is a well**: changing the colour of any single edge never lowers the number of even four-cycles through it. -/
theorem well (L : Level a b r) (av : Avoids a b r) {x z : V} (hx : x ≠ z) :
    evenCycles r x z ≤ evenCycles (flip r x z) x z := by
  rw [flip_swaps]; exact even_le_odd L av hx

/-- **The cube**: `S x z · (S³) x z = (b-a)² + 4 u(xz) + 8 Σ {u(yz) : y seen from x with the other colour}`. -/
theorem cube_law (L : Level a b r) {x z : V} (hx : x ≠ z) :
    s r x z * ∑ y, s r x y * ∑ w, s r y w * s r w z
      = ((b:ℤ) - a) ^ 2 + 4 * u a b r x z + 8 * otherSum a b r x z := by
  have h := L.col
  have one : s r x z * s r x z = 1 := s_sq r hx
  have hD := L.missing z
  have key := FourCycles.same_eq h hx _ rfl
  rw [same_is hx] at key
  have P := parts (a := a) (b := b) r x z
  rw [FourCycles.cube h]
  linear_combination ((Fintype.card V : ℤ) - 1) * one - 4 * key - hD - 8 * P

/-- For `b = a + 1` the balanced colourings of theorem 9 are in this setting. -/
theorem Balanced.toLevel [Nonempty V] {a : ℕ} {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) {ε : ℤ}
    (B : Balanced a (a + 1) r ε) : Level a (a + 1) r where
  symm := hr
  card := B.card
  level i := by rw [(next_level a r ε B).2 i]; push_cast; ring

/-- In a good colouring `S` is the sign of its cube: `S x z · (S³) x z ≥ 1`. -/
theorem cube_sign (L : Level a b r) (av : Avoids a b r) {x z : V} (hx : x ≠ z) :
    1 ≤ s r x z * ∑ y, s r x y * ∑ w, s r y w * s r w z := by
  have nn := deficit_nonneg a b r av
  have O : 0 ≤ otherSum a b r x z := sum_nonneg fun y _ => nn y z
  have hD := L.missing z
  rw [L.card] at hD; push_cast at hD
  have sq : 1 ≤ ((b:ℤ) - a) ^ 2 := by
    have : (b:ℤ) - a ≠ 0 := by intro e; rw [e] at hD; omega
    have : 0 < ((b:ℤ) - a) ^ 2 := by positivity
    linarith
  rw [cube_law L hx]; linarith [nn x z]

end BookMatrix


#print axioms BookMatrix.Level.missing
#print axioms BookMatrix.four_cycle_law
#print axioms BookMatrix.cube_law
#print axioms BookMatrix.even_le_odd
#print axioms BookMatrix.flip_swaps
#print axioms BookMatrix.well
#print axioms BookMatrix.cube_sign
#print axioms BookMatrix.Balanced.toLevel
