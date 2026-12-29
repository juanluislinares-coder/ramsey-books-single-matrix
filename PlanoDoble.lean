import Plano

/-!
# The two-copy construction in Theorem 7

The point set is Bool × X. Rows of the matrix in the two copies have
the same sum. The crossing block is I−A. All counts use ℤ.
-/
open Finset BigOperators

namespace BookMatrix.Affine

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
variable {q : ℕ} (P : Plane X D q) (σ : D → ℤ)

/-- The matrix T of the doubled colouring. -/
def doubled (x y : Bool × X) : ℤ :=
  unitEntry x.2 y.2 + if x.1 = y.1 then A P σ x.2 y.2 else -A P σ x.2 y.2

omit [DecidableEq D] in
theorem doubled_symm (x y : Bool × X) : doubled P σ x y = doubled P σ y x := by
  unfold doubled
  rw [A_symm P σ x.2 y.2]
  simp [unitEntry, eq_comm]

omit [DecidableEq D] in
theorem doubled_diag (x : Bool × X) : doubled P σ x x = 1 := by
  simp [doubled, A_diag, unitEntry]

omit [DecidableEq D] in
theorem doubled_pm (pm : ∀ u, σ u = 1 ∨ σ u = -1) (x y : Bool × X) (_hne : x ≠ y) :
    doubled P σ x y = 1 ∨ doubled P σ x y = -1 := by
  by_cases d : x.2 = y.2
  · simp [doubled, unitEntry, d, A_diag]
  · rcases A_pm P σ pm x.2 y.2 d with h | h <;>
      simp only [doubled, unitEntry, d, ↓reduceIte, h] <;> split_ifs <;> norm_num

omit [DecidableEq D] in
theorem doubled_row (x : Bool × X) : ∑ y, doubled P σ x y = 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  have pair (z : X) : doubled P σ x (true,z) + doubled P σ x (false,z) =
      2 * unitEntry x.2 z := by
    cases x with
    | mk b i => cases b <;> simp [doubled] <;> ring
  rw [sum_congr rfl (fun z _ => pair z), ← mul_sum]
  simp [unitEntry]

/- The cancellation of the mixed I and A terms when summing over the two
copies. This identity does not yet need any incidence counts. -/
omit [DecidableEq D] in
theorem doubled_square_aux (x y : Bool × X) :
    ∑ z, doubled P σ x z * doubled P σ z y =
    2*unitEntry x.2 y.2 +
      (if x.1 = y.1 then (2:ℤ) else -2) * ∑ z, A P σ x.2 z * A P σ z y.2 := by
  have pair (z : X) :
      doubled P σ x (true,z) * doubled P σ (true,z) y +
      doubled P σ x (false,z) * doubled P σ (false,z) y =
        2*(unitEntry x.2 z * unitEntry z y.2) +
        (if x.1 = y.1 then (2:ℤ) else -2) * (A P σ x.2 z * A P σ z y.2) := by
    rcases x with ⟨b,i⟩
    rcases y with ⟨c,j⟩
    cases b <;> cases c <;> simp [doubled] <;> ring
  have id : ∑ z, unitEntry x.2 z * unitEntry z y.2 = unitEntry x.2 y.2 := by
    simp [unitEntry]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib,
    sum_congr rfl (fun z _ => pair z), sum_add_distrib, ← mul_sum, id, ← mul_sum]

theorem doubled_le (pm : ∀ u, σ u = 1 ∨ σ u = -1)
    (r : ℤ) (sr : ∑ u, σ u = r) (r2 : 2 ≤ r) (_rq : r ≤ (q:ℤ)-1)
    (x y : Bool × X) (hne : x ≠ y) :
    ∑ z, doubled P σ x z * doubled P σ z y ≤ 2*(r^2+2*r-1) := by
  rw [doubled_square_aux, affine_square P σ pm r sr]
  by_cases eq : x.2 = y.2
  · have ne : x.1 ≠ y.1 := fun h => hne (Prod.ext h eq)
    simp only [eq, if_neg ne, unitEntry, ↓reduceIte, A_diag]
    nlinarith [sq_nonneg r, sq_nonneg (q:ℤ)]
  · rcases A_pm P σ pm x.2 y.2 eq with h | h <;>
      simp only [h, unitEntry, if_neg eq] <;>
      split_ifs <;> nlinarith

/-- The colouring can be recovered from T without assumptions on its
diagonal as a Boolean relation. The graph itself ignores loops. -/
theorem doubled_avoids (pm : ∀ u, σ u = 1 ∨ σ u = -1)
    (r : ℤ) (sr : ∑ u, σ u = r) (r2 : 2 ≤ r) (rq : r ≤ (q:ℤ)-1)
    (a : ℕ) (size : 4*(a:ℤ) = 2*(q:ℤ)^2 + 2*(r^2+2*r-1)) :
    ∃ col : Bool × X → Bool × X → Bool, (∀ x y, col x y = col y x) ∧
    Avoids a a col ∧ ∀ x y, T 0 col x y = doubled P σ x y := by
  obtain ⟨col,sy,eq⟩ := from_matrix 0 (doubled P σ) (doubled_symm P σ)
    (doubled_pm P σ pm) (fun x => by rw [doubled_row, doubled_diag]; norm_num)
  refine ⟨col,sy,(criterion a a col sy).mpr ?_,eq⟩
  intro x y ne
  simp only [sub_self, eq, Fintype.card_prod, Fintype.card_bool, P.points]
  push_cast
  exact (doubled_le P σ pm r sr r2 rq x y ne).trans (by linarith)

/-- The vertices on one side of the cut. -/
def side (X : Type) [Fintype X] (b : Bool) : Finset (Bool × X) :=
  univ.map ⟨fun i => (b,i),fun _ _ h => congrArg Prod.snd h⟩

omit [DecidableEq X] in
theorem side_disjoint (X : Type) [Fintype X] : Disjoint (side X true) (side X false) := by
  rw [disjoint_left]
  rintro ⟨b,i⟩
  simp [side]

omit [DecidableEq X] in
theorem side_size (b : Bool) : (side X b).card = Fintype.card X := by simp [side]

omit [DecidableEq D] in
theorem doubled_cut (r : ℤ) (sr : ∑ u, σ u = r)
    (col : Bool × X → Bool × X → Bool) (eq : ∀ x y, T 0 col x y = doubled P σ x y) :
    ∑ x ∈ side X true, ∑ y ∈ side X false, s col x y =
      -((q:ℤ)^2 * (r*(q-1)-1)) := by
  have pair (i j : X) : s col (true,i) (false,j) = unitEntry i j - A P σ i j := by
    rw [← T_off 0 col (show (true,i) ≠ (false,j) by simp), eq]
    simp [doubled,sub_eq_add_neg]
  simp only [side, sum_map, Function.Embedding.coeFn_mk, pair, sum_sub_distrib,
    A_row, unitEntry, sum_ite_eq, mem_univ, ↓reduceIte, sr, sum_const, card_univ, nsmul_eq_mul, P.points]
  push_cast
  ring

/-- A vector with all entries ±1 on the doubled plane. -/
def contrast (x : Bool × X) : ℤ := if x.1 then 1 else -1

omit [DecidableEq D] in
theorem doubled_contrast (r : ℤ) (sr : ∑ u, σ u = r) (x : Bool × X) :
    ∑ y, doubled P σ x y * contrast y = 2*r*((q:ℤ)-1) * contrast x := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  have pair (z : X) :
      doubled P σ x (true,z) * contrast (true,z) +
      doubled P σ x (false,z) * contrast (false,z) =
        2 * A P σ x.2 z * contrast x := by
    rcases x with ⟨b,i⟩
    cases b <;> simp [doubled, contrast] <;> ring
  rw [sum_congr rfl (fun z _ => pair z), ← sum_mul, ← mul_sum, A_row, sr]
  ring

end BookMatrix.Affine
#print axioms BookMatrix.Affine.doubled_avoids
#print axioms BookMatrix.Affine.doubled_cut
#print axioms BookMatrix.Affine.doubled_contrast
