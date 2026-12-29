import Pell
import MatrizPell

/-! # Theorem 6, parameter and matrix conclusions at the same indices -/
namespace BookMatrix.Pell

theorem theorem6 {c : ℤ} {n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n)
    (ok : c ≠ 2 ∨ n ≠ 1) :
    let p := params c n
    Valid c p ∧ (∀ (V : Type) [Fintype V] [DecidableEq V],
      (Fintype.card V : ℤ) = p.N →
        ((∃ r : V → V → Bool, IsSRG r p.k p.lam p.μ) ↔
          ∃ M : V → V → ℤ, Fits c p M)) := by
  intro p
  have h : Valid c p := family hc hn ok
  exact ⟨h, fun V _ _ => graph_iff_matrix V c p h⟩

#print axioms theorem6
end BookMatrix.Pell
