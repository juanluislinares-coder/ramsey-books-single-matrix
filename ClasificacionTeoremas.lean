import Clasificacion

/-! # Classification, equality in the excess bound, and the SRG conjecture -/

open Finset BigOperators
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Degrees and diagonal entries determine one another. -/
theorem diagonal_eq_iff_degree_eq (e : ℤ) (r : V → V → Bool) (i j : V) :
    T e r i i = T e r j j ↔ deg true r i = deg true r j := by
  rw [T_diag, T_diag, signed_degree, signed_degree]
  omega

/-- The two possible sums of distinct diagonal values, with the edge colour. -/
private theorem pair_sums (a b : ℕ) (c : ℤ) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ) + b) + c) (i j : V)
    (hne : T ((b:ℤ)-a) r i i ≠ T ((b:ℤ)-a) r j j) :
    (r i j = true ∧ T ((b:ℤ)-a) r i i + T ((b:ℤ)-a) r j j = -2*c) ∨
    (r i j = false ∧ T ((b:ℤ)-a) r i i + T ((b:ℤ)-a) r j j = 2*c) := by
  have ne : i ≠ j := fun h => hne (by rw [h])
  have rel := two_values a b c r hr pf hN i j hne
  rw [T_off _ _ ne] at rel
  cases col : r i j
  · right
    refine ⟨rfl, ?_⟩
    simp [s, ne, col] at rel
    omega
  · left
    refine ⟨rfl, ?_⟩
    simp [s, ne, col] at rel
    omega

/-- Theorem 3. The three alternatives, including the two realised degrees,
the constant colour across degree classes and both signs at the scalar level. -/
theorem classification (a b : ℕ) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r) :
    (∀ i j, deg true r i = deg true r j) ∨
    ((Fintype.card V = 2*a+b ∨ Fintype.card V = a+2*b) ∧
      (∃ x z, deg true r x ≠ deg true r z ∧
        ∀ w, deg true r w = deg true r x ∨ deg true r w = deg true r z) ∧
      ∃ col, ∀ i j, deg true r i ≠ deg true r j → r i j = col) ∨
    (Fintype.card V = 2*(a+b) ∧ ∃ t : ℤ, 0 < t ∧
      (∀ i, T ((b:ℤ)-a) r i i = t ∨ T ((b:ℤ)-a) r i i = -t) ∧
      (∃ i, T ((b:ℤ)-a) r i i = t) ∧ (∃ j, T ((b:ℤ)-a) r j j = -t) ∧
      ∀ i j, ∑ k, T ((b:ℤ)-a) r i k * T ((b:ℤ)-a) r k j =
        if i = j then (Fintype.card V : ℤ) - 1 + t ^ 2 else 0) := by
  by_cases reg : ∀ i j, deg true r i = deg true r j
  · exact Or.inl reg
  right
  push Not at reg
  obtain ⟨x,z,xz⟩ := reg
  let δ : V → ℤ := fun i => T ((b:ℤ)-a) r i i
  have eq (i j : V) : δ i = δ j ↔ deg true r i = deg true r j :=
    diagonal_eq_iff_degree_eq _ _ i j
  have dxz : δ x ≠ δ z := mt (eq x z).mp xz
  let c := (Fintype.card V : ℤ) - 2 * ((a:ℤ)+b)
  have hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ)+b) + c := by dsimp [c]; ring
  have pair (i j : V) (h : δ i ≠ δ j) :
      (r i j = true ∧ δ i + δ j = -2*c) ∨ (r i j = false ∧ δ i + δ j = 2*c) :=
    pair_sums a b c r hr pf hN i j h
  have p := pair x z dxz
  have two (w : V) : δ w = δ x ∨ δ w = δ z := by
    by_cases wx : δ w = δ x
    · exact Or.inl wx
    by_cases wz : δ w = δ z
    · exact Or.inr wz
    have q := pair w x wx
    have s' := pair w z wz
    omega
  by_cases zero : c = 0
  · right
    have hN0 : (Fintype.card V : ℤ) = 2 * ((a:ℤ)+b) := by omega
    refine ⟨by omega, ?_⟩
    obtain ⟨u,v,pos,opp⟩ : ∃ u v : V, 0 < δ u ∧ δ v = -δ u := by
      by_cases hx : 0 < δ x
      · exact ⟨x,z,hx,by omega⟩
      · exact ⟨z,x,by omega,by omega⟩
    refine ⟨δ u,pos,?_,⟨u,rfl⟩,⟨v,opp⟩,perfect_level a b r hr pf hN0 u⟩
    intro w
    change δ w = δ u ∨ δ w = -δ u
    have := two w
    have := two u
    omega
  · left
    have xd : d r x ≠ d r z := by
      rw [signed_degree, signed_degree]
      omega
    have orders := nonregular_orders a b r hr pf x z xd
    refine ⟨by omega, ⟨x,z,xz,?_⟩, r x z, ?_⟩
    · intro w
      rw [← eq, ← eq]
      exact two w
    · intro i j h
      have ij := mt (eq i j).mp h
      have pij := pair i j ij
      have ti := two i
      have tj := two j
      have sum : δ i + δ j = δ x + δ z := by omega
      rcases p with ⟨c1,h1⟩ | ⟨c1,h1⟩ <;> rcases pij with ⟨c2,h2⟩ | ⟨c2,h2⟩ <;>
        first | exact c2.trans c1.symm | exfalso; omega

/-- Theorem 4, including the condition for equality. -/
theorem excess_equality (a b : ℕ) (c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ)+b) + c) :
    ∃ t : ℤ, (∀ i, T ((b:ℤ) - a) r i i = t) ∧
      (c-1) * ((Fintype.card V : ℤ)-1) = t^2 - (2*t - ((b:ℤ)-a))^2 ∧
      (c-1) * ((Fintype.card V : ℤ)-1) ≤ t^2 ∧
      ((c-1) * ((Fintype.card V : ℤ)-1) = t^2 ↔ (b:ℤ)-a = 2*t) := by
  obtain ⟨t, diag, id, le⟩ := excess a b c ha hab hc r hr pf hN
  refine ⟨t,diag,by linarith,le,?_⟩
  constructor
  · intro heq
    have h : (2*t - ((b:ℤ)-a))^2 = 0 := by linarith
    have hz := eq_zero_of_pow_eq_zero h
    omega
  · intro heq
    rw [heq] at id
    simpa using id


/-- In a monochromatic complete graph every edge has N−2 pages. -/
private theorem all_pages (r : V → V → Bool) (c : Bool)
    (mono : ∀ i j, i ≠ j → r i j = c) (x y : V) (hne : x ≠ y) :
    pagesOf c r x y = Fintype.card V - 1 - 1 := by
  have eq : univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = c ∧ r y z = c) =
      (univ.erase x).erase y := by
    ext z
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,
      fun h => ⟨h.2,h.1,mono x z h.2.symm,mono y z h.1.symm⟩⟩
  rw [pagesOf, eq, card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ]

private theorem pos_degree_iff (r : V → V → Bool) (c : Bool) (x : V) :
    0 < deg c r x ↔ ∃ y, x ≠ y ∧ r x y = c := by
  simp [deg, Finset.card_pos, Finset.Nonempty]

/-- The strict inequality on N forces both colours to occur. -/
theorem both_colours_above (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (r : V → V → Bool) (pf : Perfect a b r) (above : 2*(a+b) < Fintype.card V) :
    (∃ x y, x ≠ y ∧ r x y = true) ∧ (∃ x y, x ≠ y ∧ r x y = false) := by
  obtain ⟨x,y,ne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card V by omega)
  constructor
  · by_contra h
    push Not at h
    have mono (i j : V) (ij : i ≠ j) : r i j = false := by
      simpa using h i j ij
    have e := (pf x y ne).2 (mono x y ne)
    rw [bluePages, all_pages r false mono x y ne] at e
    omega
  · by_contra h
    push Not at h
    have mono (i j : V) (ij : i ≠ j) : r i j = true := by
      simpa using h i j ij
    have e := (pf x y ne).1 (mono x y ne)
    rw [redPages, all_pages r true mono x y ne] at e
    omega

/-- The last assertion of Theorem 3, in ordinary graph parameters. -/
theorem srg_above (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (pf : Perfect a b r)
    (above : 2*(a+b) < Fintype.card V) :
    ∃ k : ℤ, IsSRG r k ((a:ℤ)-1) ((b:ℤ)+1+2*k-Fintype.card V) := by
  obtain ⟨⟨x,y,xy,red⟩,⟨u,v,uv,blue⟩⟩ := both_colours_above a b ha hab r pf above
  let k : ℤ := deg true r x
  let c := (Fintype.card V : ℤ) - 2 * ((a:ℤ)+b)
  have hN : (Fintype.card V : ℤ) = 2 * ((a:ℤ)+b) + c := by dsimp [c]; ring
  have reg (i : V) : (deg true r i : ℤ) = k := by
    have dx := regular_above a b c ha hab (by omega) r hr pf hN i x
    rw [signed_degree, signed_degree] at dx
    dsimp [k]
    omega
  have pos : 0 < k := by
    have := (pos_degree_iff r true x).mpr ⟨y,xy,red⟩
    dsimp [k]
    omega
  have proper : k < (Fintype.card V : ℤ) - 1 := by
    have h := deg_add r u
    rw [reg] at h
    have := (pos_degree_iff r false u).mpr ⟨v,uv,blue⟩
    omega
  exact ⟨k,(srg_iff_regular_perfect a b k r hr pos proper).mpr ⟨reg,pf⟩⟩

/-- The two book sizes attached to an actual nontrivial SRG are positive.
We obtain them from one edge and one non-edge, avoiding any subtraction in ℕ. -/
theorem IsSRG.perfect_sizes {r : V → V → Bool} {k l μ : ℤ} (g : IsSRG r k l μ) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      (a:ℤ) = l+1 ∧ (b:ℤ) = (Fintype.card V : ℤ)-1-2*k+μ ∧ Perfect a b r := by
  have pos := g.pos
  have proper := g.proper
  have nonempty := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨x⟩ := nonempty
  have degx := g.degree x
  have htot := deg_add r x
  obtain ⟨y,xy,red⟩ := (pos_degree_iff r true x).mp (by omega)
  obtain ⟨z,xz,blue⟩ := (pos_degree_iff r false x).mp (by omega)
  have adj := g.adj x y xy red
  have nonadj := g.nonadj x z xz blue
  have pair := blue_pair r g.symm x z xz blue
  rw [g.degree, g.degree] at pair
  let a := redPages r x y + 1
  let b := bluePages r x z + 1
  have ha : (a:ℤ) = l + 1 := by dsimp [a]; omega
  have hb : (b:ℤ) = (Fintype.card V : ℤ)-1-2*k+μ := by dsimp [b]; omega
  refine ⟨a,b,by dsimp [a]; omega,by dsimp [b]; omega,ha,hb,?_⟩
  have gp : IsSRG r k ((a:ℤ)-1) ((b:ℤ)+1+2*k-Fintype.card V) := by
    rw [show (a:ℤ)-1 = l by omega, show (b:ℤ)+1+2*k-Fintype.card V = μ by omega]
    exact g
  exact ((srg_iff_regular_perfect a b k r g.symm pos proper).mp gp).2

/-- Interchanging the colours allows us to impose a ≤ b. -/
theorem Perfect.swap {a b : ℕ} {r : V → V → Bool} (pf : Perfect a b r) :
    Perfect b a (fun i j => !(r i j)) := by
  intro x y xy
  constructor
  · intro h
    have col : r x y = false := by simpa using h
    simpa [redPages,bluePages,pagesOf] using (pf x y xy).2 col
  · intro h
    have col : r x y = true := by simpa using h
    simpa [redPages,bluePages,pagesOf] using (pf x y xy).1 col

/-- Faudree–Rousseau–Sheehan, Conjecture 2. Integer bounds suffice for
integer-valued expressions. All finite vertex sets are allowed. -/
def SRGBounded : Prop :=
  ∃ C : ℤ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (r : W → W → Bool) (k l μ : ℤ), IsSRG r k l μ →
      2 * ((k-l-1) + (k-μ)) - Fintype.card W ≤ C

/-- A uniform upper bound for excess over all perfect colourings. -/
def PerfectBounded : Prop :=
  ∃ C : ℤ, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (r : W → W → Bool) (a b : ℕ), 1 ≤ a → a ≤ b →
      (∀ i j, r i j = r j i) → Perfect a b r →
      (Fintype.card W : ℤ) - 2 * ((a:ℤ)+b) ≤ C

/-- Theorem 5. Transfer in both directions, on graphs rather than on
feasible parameter tuples. No upper bound is assumed unconditionally. -/
theorem bounded_iff : SRGBounded ↔ PerfectBounded := by
  constructor
  · rintro ⟨C, bound⟩
    refine ⟨max 0 (C+2), ?_⟩
    intro W _ _ r a b ha hab hr pf
    by_cases above : 2*(a+b) < Fintype.card W
    · obtain ⟨k, g⟩ := srg_above a b ha hab r hr pf above
      have := bound W r _ _ _ g
      exact le_trans (by omega : (Fintype.card W : ℤ) - 2 * ((a:ℤ)+b) ≤ C+2)
        (le_max_right _ _)
    · exact le_trans (by omega : (Fintype.card W : ℤ) - 2 * ((a:ℤ)+b) ≤ 0)
        (le_max_left _ _)
  · rintro ⟨C, bound⟩
    refine ⟨C-2, ?_⟩
    intro W _ _ r k l μ g
    obtain ⟨a,b,ha,hb,ea,eb,pf⟩ := g.perfect_sizes
    rcases le_total a b with ab | ba
    · have := bound W r a b ha ab g.symm pf
      omega
    · have sy (i j : W) : (!(r i j)) = (!(r j i)) := by rw [g.symm i j]
      have := bound W (fun i j => !(r i j)) b a hb ba sy pf.swap
      omega

end BookMatrix
#print axioms BookMatrix.classification
#print axioms BookMatrix.srg_above
#print axioms BookMatrix.excess_equality
#print axioms BookMatrix.bounded_iff
