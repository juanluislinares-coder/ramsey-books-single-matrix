import Piezas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # The pieces are connected components (TK-2404, 2026-12-29)
The deficit graph joins `i` and `j` when `u i j > 0`; a piece is a connected component of that graph.
Theorem 9: a balanced coloring avoiding both books has one piece, or several pieces all of even size, or exactly two
pieces of `a + b` points each. -/
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

theorem deficit_symm (a b : ℕ) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) :
    u a b r i j = u a b r j i := by
  have p : ∀ c, pagesOf c r i j = pagesOf c r j i := by
    intro c; unfold pagesOf
    congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; tauto
  unfold u
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), hr j i]
    unfold redPages bluePages
    rw [p true, p false]

theorem deficit_nonneg (a b : ℕ) (r : V → V → Bool) (av : Avoids a b r) (i j : V) : 0 ≤ u a b r i j := by
  unfold u
  by_cases h : i = j
  · rw [if_pos h]
  · rw [if_neg h]
    have A := av i j h
    cases c : r i j <;> simp [c] at A ⊢ <;> omega

/-- The deficit graph: `i` and `j` are joined when the edge `ij` misses at least one page. -/
def deficitGraph (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) : SimpleGraph V where
  Adj i j := 0 < u a b r i j
  symm := fun i j h => by show 0 < u a b r j i; rw [deficit_symm a b hr j i]; exact h
  loopless := ⟨fun i h => by simp [u] at h⟩

/-- The points of a piece. -/
noncomputable def piece (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (C : (deficitGraph a b r hr).ConnectedComponent) : Finset V := by
  classical exact univ.filter fun v => (deficitGraph a b r hr).connectedComponentMk v = C

theorem mem_piece (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (C : (deficitGraph a b r hr).ConnectedComponent) (v : V) :
    v ∈ piece a b r hr C ↔ (deficitGraph a b r hr).connectedComponentMk v = C := by
  classical simp [piece]

theorem piece_nonempty (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (C : (deficitGraph a b r hr).ConnectedComponent) : (piece a b r hr C).Nonempty := by
  obtain ⟨v, hv⟩ := C.exists_rep
  exact ⟨v, (mem_piece a b r hr C v).2 hv⟩

/-- A set is a union of pieces exactly when no page is missing between it and the rest. -/
theorem union_of_pieces_iff (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r)
    (X : Finset V) :
    (∃ S : Set (deficitGraph a b r hr).ConnectedComponent,
        ∀ v, v ∈ X ↔ (deficitGraph a b r hr).connectedComponentMk v ∈ S)
      ↔ ∀ i ∈ X, ∀ j ∈ Xᶜ, u a b r i j = 0 := by
  constructor
  · rintro ⟨S, hS⟩ i iX j jX
    by_contra ne
    have adj : (deficitGraph a b r hr).Adj i j :=
      lt_of_le_of_ne (deficit_nonneg a b r av i j) (Ne.symm ne)
    have e := SimpleGraph.ConnectedComponent.sound adj.reachable
    exact (mem_compl.1 jX) ((hS j).2 (e ▸ (hS i).1 iX))
  · intro cl
    refine ⟨{C | ∃ v ∈ X, (deficitGraph a b r hr).connectedComponentMk v = C}, fun v => ⟨fun h => ⟨v, h, rfl⟩, ?_⟩⟩
    rintro ⟨w, wX, e⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact e
    clear e
    induction p with
    | nil => exact wX
    | cons h _ ih =>
      refine ih ?_
      by_contra n
      exact absurd (cl _ wX _ (mem_compl.2 n)) (ne_of_gt h)

theorem piece_closed (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r)
    (C : (deficitGraph a b r hr).ConnectedComponent) :
    ∀ i ∈ piece a b r hr C, ∀ j ∈ (piece a b r hr C)ᶜ, u a b r i j = 0 :=
  (union_of_pieces_iff a b r hr av _).1 ⟨{C}, fun v => by rw [mem_piece]; rfl⟩

/-- **Balanced**: `2(a+b)` points and every row of `T` adds the same `ε = ±1`. -/
structure Balanced (a b : ℕ) (r : V → V → Bool) (ε : ℤ) : Prop where
  card : Fintype.card V = 2 * (a + b)
  sign : ε = 1 ∨ ε = -1
  row : ∀ i, ∑ j, T ((b:ℤ) - a) r i j = ε

theorem Balanced.level {a b : ℕ} {r : V → V → Bool} {ε : ℤ} (B : Balanced a b r ε) (i : V) :
    2 * d r i + ((b:ℤ) - a) = ε := by
  have := B.row i; rw [T_row, T_diag] at this; linarith

/-- **Theorem 9, first part**, for every union of pieces `X`. -/
theorem sees_union (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (ε : ℤ)
    (B : Balanced a b r ε) (X : Finset V)
    (un : ∃ S : Set (deficitGraph a b r hr).ConnectedComponent,
        ∀ v, v ∈ X ↔ (deficitGraph a b r hr).connectedComponentMk v ∈ S) :
    (Even X.card ∧ ∀ i, ∑ j ∈ X, T ((b:ℤ) - a) r i j = if i ∈ X then ε else 0) ∨
    (Odd (a + b) ∧ X.card = a + b ∧ ∀ i, ∑ j ∈ X, T ((b:ℤ) - a) r i j = if i ∈ X then 0 else ε) := by
  rcases pieces a b r hr B.card ε B.sign B.level X ((union_of_pieces_iff a b r hr av X).1 un) with h | ⟨o, c, f⟩
  · exact Or.inl h
  · exact Or.inr ⟨c ▸ o, c, f⟩

/-- **Theorem 9, the three shapes.** -/
theorem trichotomy [Nonempty V] (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r) (ε : ℤ)
    (B : Balanced a b r ε) :
    Nat.card (deficitGraph a b r hr).ConnectedComponent = 1 ∨
    (2 ≤ Nat.card (deficitGraph a b r hr).ConnectedComponent ∧ ∀ C, Even (piece a b r hr C).card) ∨
    (Nat.card (deficitGraph a b r hr).ConnectedComponent = 2 ∧ Odd (a + b) ∧
      ∀ C, (piece a b r hr C).card = a + b) := by
  classical
  let G := deficitGraph a b r hr
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have size : ∀ C : G.ConnectedComponent, Odd (piece a b r hr C).card → (piece a b r hr C).card = a + b := by
    intro C o
    rcases pieces a b r hr B.card ε B.sign B.level _ (piece_closed a b r hr av C) with ⟨h, _⟩ | ⟨_, c, _⟩
    · exact absurd h (Nat.not_even_iff_odd.2 o)
    · exact c
  have tot : ∑ C : G.ConnectedComponent, (piece a b r hr C).card = 2 * (a + b) := by
    rw [← B.card, ← card_univ,
      card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := univ) (fun _ _ => by simp)]
    refine sum_congr rfl fun C _ => ?_
    congr 1
  have pos : 1 ≤ Nat.card G.ConnectedComponent := by
    haveI : Nonempty G.ConnectedComponent := ‹Nonempty V›.map G.connectedComponentMk
    exact Nat.card_pos
  by_cases ev : ∀ C : G.ConnectedComponent, Even (piece a b r hr C).card
  · rcases Nat.lt_or_ge (Nat.card G.ConnectedComponent) 2 with h | h
    · left; change Nat.card G.ConnectedComponent = 1; omega
    · exact Or.inr (Or.inl ⟨h, ev⟩)
  · right; right
    push Not at ev
    obtain ⟨C, hC⟩ := ev
    have oC := Nat.not_even_iff_odd.1 hC
    have cC := size C oC
    have oab : Odd (a + b) := cC ▸ oC
    have rest : ∑ D ∈ univ.erase C, (piece a b r hr D).card = a + b := by
      have := add_sum_erase univ (fun D : G.ConnectedComponent => (piece a b r hr D).card) (mem_univ C)
      simp only at this; omega
    obtain ⟨D, hD, oD⟩ : ∃ D ∈ univ.erase C, Odd (piece a b r hr D).card := by
      by_contra n
      push Not at n
      have : Even (∑ D ∈ univ.erase C, (piece a b r hr D).card) :=
        sum_induction _ Even (fun _ _ => Even.add) Even.zero fun D h => Nat.not_odd_iff_even.1 (n D h)
      rw [rest] at this
      exact absurd this (Nat.not_even_iff_odd.2 oab)
    have cD := size D oD
    have only : ∀ E : G.ConnectedComponent, E = C ∨ E = D := by
      intro E
      by_contra n
      push Not at n
      have h1 := add_sum_erase (univ.erase C) (fun D : G.ConnectedComponent => (piece a b r hr D).card) hD
      have hE : E ∈ (univ.erase C).erase D := by simp [n.1, n.2]
      have h2 := single_le_sum (f := fun D : G.ConnectedComponent => (piece a b r hr D).card)
        (fun _ _ => Nat.zero_le _) hE
      have h3 := (piece_nonempty a b r hr E).card_pos
      simp only at h1 h2; omega
    have two : (univ : Finset G.ConnectedComponent) = {C, D} := by
      ext E; simp [only E]
    refine ⟨?_, oab, fun E => ?_⟩
    · change Nat.card G.ConnectedComponent = 2
      rw [Nat.card_eq_fintype_card, ← card_univ, two, card_pair (Ne.symm (ne_of_mem_erase hD))]
    · rcases only E with h | h <;> rw [h] <;> assumption

/-- With an even number of points, reds minus blues at a point is odd. -/
theorem degree_odd (r : V → V → Bool) (m : ℕ) (cV : Fintype.card V = 2 * m) (i : V) : Odd (d r i) := by
  have h : Even (∑ j ∈ univ.erase i, (s r i j + 1)) := by
    refine sum_induction _ Even (fun _ _ => Even.add) Even.zero ?_
    intro j hj; unfold s; rw [if_neg (Ne.symm (ne_of_mem_erase hj))]; split_ifs <;> decide
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ, cV] at h
  have e : ∑ j ∈ univ.erase i, s r i j = d r i := by
    unfold d; rw [← add_sum_erase univ _ (mem_univ i), s_diag, zero_add]
  rw [e] at h
  have ab : 1 ≤ 2 * m := by rw [← cV]; exact Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨p, hp⟩ := h
  refine ⟨p - m, ?_⟩
  simp only [nsmul_eq_mul, mul_one] at hp
  rw [Nat.cast_sub ab] at hp; push_cast at hp; linarith

/-- For `b = a + 1` a balanced coloring has `ε = -1`, that is `T = S`. -/
theorem next_level [Nonempty V] (a : ℕ) (r : V → V → Bool) (ε : ℤ) (B : Balanced a (a + 1) r ε) :
    ε = -1 ∧ ∀ i, d r i = -1 := by
  have key : ∀ i, d r i = -1 := by
    intro i
    obtain ⟨k, hk⟩ := degree_odd r (a + (a + 1)) B.card i
    have := B.level i
    push_cast at this
    rcases B.sign with h | h <;> subst h <;> omega
  refine ⟨?_, key⟩
  obtain ⟨i⟩ := ‹Nonempty V›
  have := B.level i; rw [key i] at this; push_cast at this; linarith

/-- **Theorem 9, last part**: for `b = a + 1`, two halves are possible only when `a` is even. -/
theorem halves_need_even [Nonempty V] (a : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (av : Avoids a (a + 1) r) (ε : ℤ) (B : Balanced a (a + 1) r ε)
    (C : (deficitGraph a (a + 1) r hr).ConnectedComponent) (o : Odd (piece a (a + 1) r hr C).card) : Even a :=
  halves_parity a r hr B.card (next_level a r ε B).2 _ (piece_closed a (a + 1) r hr av C) o

end BookMatrix

#print axioms BookMatrix.union_of_pieces_iff
#print axioms BookMatrix.sees_union
#print axioms BookMatrix.trichotomy
#print axioms BookMatrix.next_level
#print axioms BookMatrix.halves_need_even
