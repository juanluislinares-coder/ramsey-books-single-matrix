import Mitades

/-! # Teorema 10 desde las componentes de déficit
Se construye una numeración de las dos mitades y se comprueba la conclusión
para cualquier numeración que respete las componentes. -/

namespace BookMatrix
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1200000

/-- La equivalencia asigna cada sumando a una componente distinta. -/
def numbersPieces (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (E : (Fin (a+b) ⊕ Fin (a+b)) ≃ V) : Prop :=
  ∃ C D : (deficitGraph a b r hr).ConnectedComponent, C ≠ D ∧
    (∀ i, LeftPart E i ∈ piece a b r hr C) ∧
    (∀ j, RightPart E j ∈ piece a b r hr D)

/-- Las dos componentes del tercer caso del teorema 9 se pueden numerar
por sendas copias de Fin (a+b). -/
theorem number_two_pieces (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (ρ : ℤ) (B : Balanced a b r ρ)
    (two : Nat.card (deficitGraph a b r hr).ConnectedComponent = 2)
    (size : ∀ C, (piece a b r hr C).card = a+b) :
    ∃ E, numbersPieces a b r hr E := by
  classical
  let G := deficitGraph a b r hr
  let e : Fin 2 ≃ G.ConnectedComponent := (Finite.equivFinOfCardEq two).symm
  let C := e 0
  let D := e 1
  have ne : C ≠ D := e.injective.ne (by decide)
  let L := (Finset.equivFinOfCardEq (size C)).symm
  let R := (Finset.equivFinOfCardEq (size D)).symm
  let f : Fin (a+b) ⊕ Fin (a+b) → V := Sum.elim (fun i => (L i).val) (fun j => (R j).val)
  have dis (i j) : (L i).val ≠ (R j).val := by
    intro h
    have hL := (mem_piece a b r hr C _).mp (L i).property
    have hR := (mem_piece a b r hr D _).mp (R j).property
    rw [h] at hL
    exact ne (hL.symm.trans hR)
  have inj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (L.injective (Subtype.ext h))
    · exact (dis i j h).elim
    · exact (dis j i h.symm).elim
    · exact congrArg Sum.inr (R.injective (Subtype.ext h))
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, B.card, two_mul]
  exact ⟨Equiv.ofBijective f bij, C, D, ne, fun i => (L i).property, fun j => (R j).property⟩

/-- El teorema 10 para una coloración equilibrada que evita ambos libros
y satisface la tercera alternativa de la tricotomía. No se presuponen
la partición numerada, el cierre del corte ni las ecuaciones de bloques. -/
theorem theorem10_components (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (av : Avoids a b r)
    (ρ : ℤ) (B : Balanced a b r ρ)
    (third : Nat.card (deficitGraph a b r hr).ConnectedComponent = 2 ∧
      Odd (a + b) ∧ ∀ C, (piece a b r hr C).card = a + b) :
    (∃ E, numbersPieces a b r hr E) ∧
    ∀ E, numbersPieces a b r hr E →
      let e := (b:ℤ) - a
      let P := blockT e r (LeftPart E) (LeftPart E)
      let X := blockT e r (LeftPart E) (RightPart E)
      let R := blockT e r (RightPart E) (RightPart E)
      let L₁ := blockL a b r (LeftPart E)
      let L₂ := blockL a b r (RightPart E)
      P * X = -(X * R) ∧ L₁ * X = X * L₂ ∧
        (a+b ≤ X.rank + 2 → b = a+1 ∧ P.charpoly = (-R).charpoly ∧ L₁.charpoly = L₂.charpoly) := by
  refine ⟨number_two_pieces a b r hr ρ B third.1 third.2.2, ?_⟩
  rintro E ⟨C,D,ne,hL,hR⟩
  apply theorem10 a b ha hab r hr ρ B E (Fintype.card_fin _)
  intro i j
  apply piece_closed a b r hr av C _ (hL i) _
  apply Finset.mem_compl.mpr
  intro bad
  exact ne (((mem_piece a b r hr C _).mp bad).symm.trans ((mem_piece a b r hr D _).mp (hR j)))

end BookMatrix
#print axioms BookMatrix.number_two_pieces
#print axioms BookMatrix.theorem10_components
