import Extremos

/-! # The degree-gap hypothesis in Theorem 7 is necessary

In the complete bipartite red graph each colour avoids its forbidden book,
but the whole cut between the parts is red. The squared discrepancy bound
fails for every m>14 although N=2(a+b) and s=0.
-/

namespace BookMatrix.Sharpness

open Finset

abbrev Part (m : ℕ) := Bool × Fin m

variable {m : ℕ}

def side (m : ℕ) (b : Bool) : Finset (Part m) :=
  ({b} : Finset Bool) ×ˢ (univ : Finset (Fin m))

def bipartite (x y : Part m) : Bool := decide (x.1 ≠ y.1)

theorem side_size (b : Bool) : (side m b).card = m := by simp [side]

theorem side_mem (b : Bool) (x : Part m) : x ∈ side m b ↔ x.1 = b := by
  simp only [side, mem_product, mem_singleton, mem_univ, and_true]

theorem avoids_bipartite (hm : 2 ≤ m) :
    Avoids 1 (m-1) (bipartite (m := m)) := by
  intro x y h
  constructor
  · intro hp
    have hxy : x.1 ≠ y.1 := of_decide_eq_true hp
    unfold redPages pagesOf
    rw [Nat.lt_one_iff, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_, _, _, hu, hv⟩ := mem_filter.mp hz
    have hxz : x.1 ≠ z.1 := of_decide_eq_true hu
    have hyz : y.1 ≠ z.1 := of_decide_eq_true hv
    cases hx : x.1 <;> cases hy : y.1 <;> cases hz' : z.1 <;> simp_all
  · intro hp
    have hxy : x.1 = y.1 := by simpa [bipartite] using hp
    let W := side m x.1
    have hx : x ∈ W := (side_mem _ x).mpr rfl
    have hy : y ∈ W.erase x := mem_erase.mpr ⟨h.symm, (side_mem _ y).mpr hxy.symm⟩
    have hs : bluePages bipartite x y ≤ ((W.erase x).erase y).card := by
      apply card_le_card
      intro z hz
      obtain ⟨_, hx', hy', hu, _⟩ := mem_filter.mp hz
      have hzx : x.1 = z.1 := by simpa [bipartite] using hu
      exact mem_erase.mpr ⟨hy', mem_erase.mpr ⟨hx', (side_mem _ z).mpr hzx.symm⟩⟩
    rw [card_erase_of_mem hy, card_erase_of_mem hx, show W.card = m from side_size _] at hs
    omega

theorem counterexample (hm : 14 < m) :
    let r := bipartite (m := m)
    let X := side m false
    let Y := side m true
    let N := Fintype.card (Part m)
    (∀ i j, r i j = r j i) ∧ Avoids 1 (m-1) r ∧
    2 ≤ N ∧ N = 2*(1+(m-1)) ∧ N < (((m-1 : ℕ) : ℤ)-1)^2 ∧ Disjoint X Y ∧
    7*(N : ℤ)*(X.card*Y.card) < (∑ i ∈ X, ∑ j ∈ Y, s r i j)^2 := by
  dsimp only
  have hN : Fintype.card (Part m) = 2*m := by simp [Part]
  have cut (i : Part m) (hi : i ∈ side m false) (j : Part m) (hj : j ∈ side m true) :
      s bipartite i j = 1 := by
    have hi' := (side_mem _ i).mp hi
    have hj' := (side_mem _ j).mp hj
    have h : i ≠ j := by rintro rfl; simp_all
    simp [s, h, bipartite, hi', hj']
  refine ⟨fun i j => by simp [bipartite, ne_comm], avoids_bipartite (by omega),
    by omega, by omega, ?_, ?_, ?_⟩
  · have he : (((m-1 : ℕ) : ℤ)-1) = (m:ℤ)-2 := by omega
    rw [he]
    have hn : (Fintype.card (Part m) : ℤ) = 2*m := by omega
    have h' : (14:ℤ) < m := by omega
    nlinarith
  · apply disjoint_left.mpr
    intro i hi hj
    have ht := (side_mem _ i).mp hi
    have hf := (side_mem _ i).mp hj
    simp_all
  · have hcut : (∑ i ∈ side m false, ∑ j ∈ side m true, s bipartite i j) = (m:ℤ)^2 := by
      rw [sum_congr rfl (fun i hi => sum_congr rfl (cut i hi))]
      simp [side_size, pow_two]
    rw [hcut, hN, side_size, side_size]
    push_cast
    have h' : (14:ℤ) < m := by omega
    have hpos : 0 < (m:ℤ)^3 := by positivity
    linarith only [mul_lt_mul_of_pos_right h' hpos]

#print axioms avoids_bipartite
#print axioms counterexample

end BookMatrix.Sharpness
