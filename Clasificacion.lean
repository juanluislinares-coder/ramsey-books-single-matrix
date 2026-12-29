import MatrizUnica3

/-!
# Regularity and the two book parameters

We view a symmetric Boolean colouring as a simple red graph, by taking only
distinct pairs as edges. Values on the diagonal of the colouring are ignored
by `deg`, `redPages`, `bluePages` and the signed matrix. Parameters live in
ℤ to avoid truncated subtraction.
-/

open Finset BigOperators
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A nonempty, noncomplete strongly regular graph. Nonadjacent distinct
vertices have exactly `μ` common **red** neighbours, regardless of their
number of common blue neighbours. -/
structure IsSRG (r : V → V → Bool) (k l μ : ℤ) : Prop where
  symm : ∀ i j, r i j = r j i
  pos : 0 < k
  proper : k < (Fintype.card V : ℤ) - 1
  degree : ∀ i, (deg true r i : ℤ) = k
  adj : ∀ i j, i ≠ j → r i j = true → (redPages r i j : ℤ) = l
  nonadj : ∀ i j, i ≠ j → r i j = false → (redPages r i j : ℤ) = μ

theorem signed_degree (r : V → V → Bool) (i : V) :
    d r i = 2 * (deg true r i : ℤ) - ((Fintype.card V : ℤ) - 1) := by
  rw [deg_sub]
  have := deg_add r i
  omega

/-- Inclusion-exclusion off a red non-edge. -/
theorem blue_pair (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (i j : V) (h : i ≠ j) (hc : r i j = false) :
    (bluePages r i j : ℤ) + deg true r i + deg true r j - redPages r i j =
      (Fintype.card V : ℤ) - 2 := by
  unfold redPages bluePages pagesOf deg
  simp only [card_filter]
  push_cast
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  have eq : (Fintype.card V : ℤ) - 2 = ∑ w : V,
      ((1:ℤ) - (if w = i then 1 else 0) - (if w = j then 1 else 0)) := by
    simp [sum_sub_distrib]
    ring
  rw [eq]
  apply sum_congr rfl
  intro w _
  by_cases hi : w = i
  · subst w
    simp [h, h.symm, hr j i, hc]
  by_cases hj : w = j
  · subst w
    simp [h, h.symm, hc]
  cases e : r i w <;> cases f : r j w <;>
    norm_num [hi, hj, Ne.symm hi, Ne.symm hj, e, f]

theorem srg_iff_regular_perfect (a b : ℕ) (k : ℤ) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (hk : 0 < k) (hk' : k < (Fintype.card V : ℤ) - 1) :
    IsSRG r k ((a:ℤ) - 1) ((b:ℤ) + 1 + 2 * k - Fintype.card V) ↔
    (∀ i, (deg true r i : ℤ) = k) ∧ Perfect a b r := by
  constructor
  · intro g
    refine ⟨g.degree, ?_⟩
    intro i j h
    constructor
    · intro col
      have := g.adj i j h col
      omega
    · intro col
      have := g.nonadj i j h col
      have x := blue_pair r hr i j h col
      rw [g.degree, g.degree] at x
      omega
  · rintro ⟨reg, pf⟩
    refine ⟨hr, hk, hk', reg, ?_, ?_⟩
    · intro i j h col
      have := (pf i j h).1 col
      omega
    · intro i j h col
      have := (pf i j h).2 col
      have x := blue_pair r hr i j h col
      rw [reg, reg] at x
      omega

end BookMatrix
#print axioms BookMatrix.srg_iff_regular_perfect
