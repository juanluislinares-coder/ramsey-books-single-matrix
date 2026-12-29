import Bloques
import Componentes
import Simetria

/-! # Theorem 10. Number the two parts by the same finite index type.
Any partition into halves with vanishing cross deficit suffices. -/
namespace BookMatrix
open Matrix
variable {V m : Type} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]

theorem theorem10 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (ρ : ℤ) (B : Balanced a b r ρ)
    (E : (m ⊕ m) ≃ V) (hm : Fintype.card m = a+b)
    (closed : ∀ i j, u a b r (LeftPart E i) (RightPart E j) = 0) :
    let e := (b:ℤ) - a
    let P := blockT e r (LeftPart E) (LeftPart E)
    let X := blockT e r (LeftPart E) (RightPart E)
    let R := blockT e r (RightPart E) (RightPart E)
    let L₁ := blockL a b r (LeftPart E)
    let L₂ := blockL a b r (RightPart E)
    P * X = -(X * R) ∧ L₁ * X = X * L₂ ∧
      (a+b ≤ X.rank + 2 → b = a+1 ∧ P.charpoly = (-R).charpoly ∧ L₁.charpoly = L₂.charpoly) := by
  intro e P X R L₁ L₂
  obtain ⟨off,h1,h2⟩ := matrix_blocks a b r hr ρ B.sign B.row E hm closed
  have card := B.card
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let δ := T e r v v
  have hd : 2 * δ - ((b:ℤ) - a) = ρ := (T_row _ r v).symm.trans (B.row v)
  have diag (i : V) : T e r i i = δ := by
    have hi := B.row i
    rw [T_row] at hi
    unfold e; omega
  have ev : Even δ := by
    obtain ⟨l,hl⟩ := degree_odd r (a+b) card v
    have hh := B.level v
    unfold δ e; rw [T_diag]
    rcases B.sign with h | h
    · exact ⟨-l, by omega⟩
    · exact ⟨-l-1, by omega⟩
  have sy (f : m → V) : (blockT e r f f)ᵀ = blockT e r f f := by
    ext i j; exact congrArg Int.cast (T_symm e hr _ _)
  have dg (f : m → V) (i : m) : blockT e r f f i i = (δ:ℝ) := congrArg Int.cast (diag _)
  have pm (f : m → V) (hf : Function.Injective f) (i j : m) (ne : i ≠ j) :
      blockT e r f f i j = 1 ∨ blockT e r f f i j = -1 := by
    have n := hf.ne ne
    cases h : r (f i) (f j) <;> simp [blockT, T_off _ _ n, s, n, h]
  exact mirror_two P X R L₁ L₂ a b δ ρ ha hab hm B.sign ev hd
    (sy _) (sy _) (dg _) (dg _)
    (pm _ (E.injective.comp Sum.inl_injective)) (pm _ (E.injective.comp Sum.inr_injective))
    off h1 h2

#print axioms theorem10
end BookMatrix
