import MatrizUnica3

/-!
# Signed directions of a finite affine plane

Equation (23) follows just from incidences.  The inputs describe the lines
through points, not the signed matrix or its quadratic relation.
-/
open Finset BigOperators

namespace BookMatrix.Affine

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- Incidence axioms, with directions indexing the parallel classes. -/
structure Plane (X D : Type) [Fintype X] [DecidableEq X] [Fintype D] (q : ℕ) where
  line : D → X → Finset X
  points : Fintype.card X = q^2
  dirs : Fintype.card D = q+1
  size : ∀ u x, (line u x).card = q
  through : ∀ u x, x ∈ line u x
  parallel : ∀ u x y, y ∈ line u x → line u y = line u x
  direction : ∀ x y, x ≠ y → ∃! u, y ∈ line u x
  meet : ∀ u v, u ≠ v → ∀ x y, (line u x ∩ line v y).card = 1

variable {q : ℕ} (P : Plane X D q)

def unitEntry (i j : X) : ℤ := if i = j then 1 else 0

def B (u : D) (i j : X) : ℤ := if j ∈ P.line u i then 1 else 0

omit [DecidableEq D] in
theorem B_symm (u : D) (i j : X) : B P u i j = B P u j i := by
  have h : j ∈ P.line u i ↔ i ∈ P.line u j :=
    ⟨fun hj => (P.parallel u i j hj).symm ▸ P.through u i,
     fun hi => (P.parallel u j i hi).symm ▸ P.through u j⟩
  simp only [B, h]

omit [DecidableEq D] in
theorem B_row (u : D) (i : X) : ∑ j, B P u i j = (q:ℤ) := by
  simp [B, P.size]

theorem B_mul (u v : D) (i j : X) :
    ∑ k, B P u i k * B P v k j = if u = v then (q:ℤ) * B P u i j else 1 := by
  have val : ∑ k, B P u i k * B P v k j = ((P.line u i ∩ P.line v j).card : ℤ) := by
    rw [sum_congr rfl (fun k _ => by rw [B_symm P v k j])]
    have aux (k : X) : B P u i k * B P v j k =
        if k ∈ P.line u i ∩ P.line v j then (1:ℤ) else 0 := by
      by_cases hu : k ∈ P.line u i <;> by_cases hv : k ∈ P.line v j <;> simp [B,hu,hv]
    rw [sum_congr rfl (fun k _ => aux k)]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [val]
  by_cases hu : u = v
  · subst v
    by_cases hj : j ∈ P.line u i
    · simp [P.parallel u i j hj, P.size, B, hj]
    · have empty : Disjoint (P.line u i) (P.line u j) := by
        apply disjoint_left.mpr
        intro k ki kj
        apply hj
        rw [← P.parallel u i k ki, P.parallel u j k kj]
        exact P.through u j
      simp [disjoint_iff_inter_eq_empty.mp empty, B, hj]
  · rw [if_neg hu, P.meet u v hu i j]
    norm_num

omit [DecidableEq D] in
theorem one_direction (f : D → ℤ) (i j : X) (h : i ≠ j) :
    ∃ u, (∑ v, f v * B P v i j) = f u := by
  obtain ⟨u,mem,uniq⟩ := P.direction i j h
  refine ⟨u, ?_⟩
  rw [sum_eq_single u]
  · simp [B, mem]
  · intro v _ ne
    have hv : j ∉ P.line v i := fun hmem => ne (uniq v hmem)
    simp [B,hv]
  · simp

omit [DecidableEq D] in
theorem B_sum (i j : X) : ∑ u, B P u i j = (q:ℤ) * unitEntry i j + 1 := by
  by_cases h : i = j
  · subst j
    simp [B,P.through, P.dirs, unitEntry]
  · obtain ⟨u,hu⟩ := one_direction P (fun _ => 1) i j h
    simpa [unitEntry,h] using hu

variable (σ : D → ℤ)

def W (i j : X) : ℤ := ∑ u, σ u * B P u i j
def A (i j : X) : ℤ := W P σ i j - (∑ u, σ u) * unitEntry i j

omit [DecidableEq D] in
theorem A_symm (i j : X) : A P σ i j = A P σ j i := by
  unfold A W
  rw [sum_congr rfl (fun u _ => by rw [B_symm P u i j])]
  simp [unitEntry, eq_comm]

omit [DecidableEq D] in
theorem A_diag (i : X) : A P σ i i = 0 := by
  simp [A, W, B, P.through, unitEntry]

omit [DecidableEq D] in
theorem A_pm (pm : ∀ u, σ u = 1 ∨ σ u = -1) (i j : X) (h : i ≠ j) :
    A P σ i j = 1 ∨ A P σ i j = -1 := by
  obtain ⟨u,hu⟩ := one_direction P σ i j h
  simpa [A,W,hu,unitEntry,h] using pm u

omit [DecidableEq D] in
theorem A_row (i : X) :
    ∑ j, A P σ i j = (∑ u, σ u) * ((q:ℤ) - 1) := by
  unfold A W
  rw [sum_sub_distrib, sum_comm, ← mul_sum]
  simp only [← mul_sum, B_row, unitEntry, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_mul]
  ring

/-- The product of sums is expanded using the two line-intersection counts. -/
theorem W_mul (pm : ∀ u, σ u = 1 ∨ σ u = -1) (i j : X) :
    ∑ k, W P σ i k * W P σ k j =
      (q:ℤ) * (q * unitEntry i j + 1) + (∑ u, σ u)^2 - (q+1) := by
  have one (u v : D) : σ u * σ v * (∑ k, B P u i k * B P v k j) =
      σ u * σ v + if v = u then (q:ℤ)* B P u i j - 1 else 0 := by
    rw [B_mul]
    by_cases h : u = v
    · subst v
      rcases pm u with hz | hz <;> simp [hz]
    · simp [h, Ne.symm h]
  have both (k : X) : W P σ i k * W P σ k j =
      ∑ u, ∑ v, σ u * σ v * (B P u i k * B P v k j) := by
    unfold W
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [sum_congr rfl (fun k _ => both k), sum_comm]
  have inner (u : D) :
      ∑ k, ∑ v, σ u * σ v * (B P u i k * B P v k j) =
        σ u * (∑ v, σ v) + ((q:ℤ)*B P u i j - 1) := by
    rw [sum_comm]
    simp only [← mul_sum, one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_congr rfl (fun u _ => inner u), sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, B_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, P.dirs]
  push_cast
  ring

/-- Equation (23). -/
theorem affine_square (pm : ∀ u, σ u = 1 ∨ σ u = -1) (r : ℤ) (sr : ∑ u, σ u = r)
    (i j : X) :
    ∑ k, A P σ i k * A P σ k j =
      ((q:ℤ)^2-r^2)*unitEntry i j + (r^2-1) - 2*r*A P σ i j := by
  have ww := W_mul P σ pm i j
  have summand (k : X) :
      A P σ i k * A P σ k j =
      W P σ i k * W P σ k j - (if k = j then r * W P σ i k else 0) -
        (if i = k then r * A P σ k j else 0) := by
    unfold A
    rw [sr]
    simp only [unitEntry]; split_ifs <;> ring
  rw [sum_congr rfl (fun k _ => summand k), sum_sub_distrib, sum_sub_distrib, ww]
  simp only [sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, A, sr]
  ring

end BookMatrix.Affine
#print axioms BookMatrix.Affine.affine_square
