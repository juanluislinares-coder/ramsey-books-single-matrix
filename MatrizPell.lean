import PellDefs
import Clasificacion

/-!
# Matrices of the parameters in Theorem 6
The matrix equation is written entrywise including the diagonal. No existence
of a graph (or of a matrix) is postulated in the equivalence below.
-/
namespace BookMatrix.Pell
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Fits (c : ℤ) (p : Params) (M : V → V → ℤ) : Prop where
  symm : ∀ i j, M i j = M j i
  diag : ∀ i, M i i = p.t
  signs : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  rows : ∀ i, ∑ j, M i j = 0
  square : ∀ i j, ∑ l, M i l * M l j = c * ((if i = j then p.N else 0) - 1)

theorem fits_iff (c : ℤ) (p : Params) (hp : Valid c p)
    (size : (Fintype.card V : ℤ) = p.N) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    IsSRG r p.k p.lam p.μ ↔ Fits c p (T (p.b - p.a) r) := by
  let a := p.a.toNat
  let b := p.b.toNat
  have A : (a : ℤ) = p.a := Int.toNat_of_nonneg (by have := hp.a_pos; omega)
  have B : (b : ℤ) = p.b := Int.toNat_of_nonneg (by have := hp.a_pos; have := hp.ab; omega)
  have lam : p.lam = (a : ℤ)-1 := by rw [A, hp.lam_eq]
  have mu : p.μ = (b : ℤ) + 1 + 2*p.k - Fintype.card V := by
    have := hp.b_eq_graph
    omega
  have h := srg_iff_regular_perfect a b p.k r hr hp.k_pos (by rw [size]; exact hp.k_lt)
  rw [← lam, ← mu, perfect_iff a b r hr, A, B] at h
  rw [h]
  have K := hp.k_eq
  have gap := hp.gap
  have ex := hp.excess
  constructor
  · rintro ⟨degrees, sq⟩
    have diag (i : V) : T (p.b-p.a) r i i = p.t := by
      rw [T_diag, signed_degree, degrees i]
      omega
    refine ⟨T_symm _ hr, diag, ?_, ?_, ?_⟩
    · intro i j hij
      rw [T_off _ _ hij]
      simp [s, hij]
    · intro i
      rw [T_row, diag]; omega
    · intro i j
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, T_sq_diag _ _ hr, diag, size, hp.row]
      · rw [if_neg hij, sq i j hij]
        linarith
  · intro H
    constructor
    · intro i
      have hi := H.diag i
      rw [T_diag, signed_degree] at hi
      omega
    · intro i j hij
      rw [H.square, if_neg hij]
      linarith

theorem graph_iff_matrix (V : Type) [Fintype V] [DecidableEq V] (c : ℤ) (p : Params)
    (hp : Valid c p) (size : (Fintype.card V : ℤ) = p.N) :
    (∃ r : V → V → Bool, IsSRG r p.k p.lam p.μ) ↔
    ∃ M : V → V → ℤ, Fits c p M := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_, (fits_iff c p hp size r h.symm).mp h⟩
  · rintro ⟨M,h⟩
    obtain ⟨r,hr,E⟩ := from_matrix (p.b-p.a) M h.symm h.signs (fun i => by
      rw [h.rows, h.diag, hp.gap]; ring)
    refine ⟨r,(fits_iff c p hp size r hr).mpr ?_⟩
    rw [show T (p.b-p.a) r = M from funext fun i => funext (E i)]
    exact h

#print axioms fits_iff
#print axioms graph_iff_matrix
end BookMatrix.Pell
