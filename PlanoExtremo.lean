import PlanoOrden

/-! # Attainment of the off-diagonal maximum and the real norm comparison -/
open Finset BigOperators
namespace BookMatrix.Affine

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
variable {q : ℕ} (P : Plane X D q) (σ : D → ℤ)

/- A negative direction exists because the sum of the q+1 signs is smaller
than q+1. Any pair of distinct points on one of its lines has entry −1. -/
omit [DecidableEq D] in
theorem negative_entry (pm : ∀ u, σ u = 1 ∨ σ u = -1)
    (r : ℤ) (sr : ∑ u, σ u = r) (r2 : 2 ≤ r) (rq : r ≤ (q:ℤ)-1) :
    ∃ i j : X, i ≠ j ∧ A P σ i j = -1 := by
  obtain ⟨u,neg⟩ : ∃ u, σ u = -1 := by
    by_contra all
    push Not at all
    have pos (u : D) : σ u = 1 := (pm u).resolve_right (all u)
    rw [sum_congr rfl (fun u _ => pos u), sum_const, card_univ, P.dirs,
      nsmul_eq_mul] at sr
    omega
  have q3 : 3 ≤ q := by omega
  have nonempty : Nonempty X := Fintype.card_pos_iff.mp (by rw [P.points]; positivity)
  obtain ⟨x⟩ := nonempty
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp
    (show 1 < (P.line u x).card by rw [P.size]; omega)
  rw [← P.parallel u x i hi] at hj
  obtain ⟨v,_,uniq⟩ := P.direction i j ij
  refine ⟨i,j,ij,?_⟩
  unfold A W
  rw [sum_eq_single u]
  · simp [B,hj,neg,unitEntry,ij]
  · intro w _ wu
    have wn : j ∉ P.line w i := fun hm => wu ((uniq w hm).trans (uniq u hj).symm)
    simp [B,wn]
  · simp

theorem doubled_max (pm : ∀ u, σ u = 1 ∨ σ u = -1)
    (r : ℤ) (sr : ∑ u, σ u = r) (r2 : 2 ≤ r) (rq : r ≤ (q:ℤ)-1) :
    (∀ x y, x ≠ y → ∑ z, doubled P σ x z * doubled P σ z y ≤ 2*(r^2+2*r-1)) ∧
    (∃ x y, x ≠ y ∧ ∑ z, doubled P σ x z * doubled P σ z y = 2*(r^2+2*r-1)) := by
  obtain ⟨i,j,ij,neg⟩ := negative_entry P σ pm r sr r2 rq
  refine ⟨doubled_le P σ pm r sr r2 rq,(true,i),(true,j),by simp [ij],?_⟩
  rw [doubled_square_aux, affine_square P σ pm r sr]
  simp [unitEntry,ij,neg]
  ring

/-- The eigenvalue certificate gives an explicit nonzero real vector
for which the bound of Theorem 7 has the right order. -/
theorem OrderWitness.real_bounds {s₀ : ℕ} {C : ℤ} (h : OrderWitness X s₀ C) :
    ∃ (a : ℕ) (col : Bool × X → Bool × X → Bool) (v : Bool × X → ℝ),
    1 ≤ a ∧ 2*(a+a) ≤ Fintype.card (Bool × X) + s₀ ∧
    2 ≤ Fintype.card (Bool × X) ∧ s₀ ≤ Fintype.card (Bool × X) ∧
    (∀ x y, col x y = col y x) ∧ Avoids a a col ∧
    0 < ∑ x, v x ^ 2 ∧
    (((s₀:ℝ)+1) * (Fintype.card (Bool × X) : ℝ)) * (∑ x, v x ^ 2) ≤
      9*(C:ℝ) * ∑ x, (∑ y, (T ((a:ℤ)-a) col x y : ℝ) * v y)^2 ∧
    Disjoint (side X true) (side X false) ∧
    7 * (((s₀:ℤ)+1) * Fintype.card (Bool × X)) *
      ((side X true).card * (side X false).card) ≤
    252*C * (∑ x ∈ side X true, ∑ y ∈ side X false, s col x y)^2 := by
  obtain ⟨a,col,e,ha,lev,_,two,sN,sy,av,pm,eig,lower,dj,cut⟩ := h
  let v : Bool × X → ℝ := fun x => contrast x
  have v2 (x : Bool × X) : v x ^ 2 = 1 := by
    rcases pm x with hx | hx <;> norm_num [v,hx]
  have pos : 0 < ∑ x, v x ^ 2 := by
    rw [sum_congr rfl (fun x _ => v2 x), sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (show 0 < Fintype.card (Bool × X) by omega)
  refine ⟨a,col,v,ha,lev,two,sN,sy,av,pos,?_,dj,cut⟩
  have vec (x : Bool × X) : ∑ y, (T ((a:ℤ)-a) col x y : ℝ) * v y = (e:ℝ)*v x := by
    rw [sub_self]
    dsimp [v]
    exact_mod_cast eig x
  have he : ((s₀:ℝ)+1) * (Fintype.card (Bool × X) : ℝ) ≤ 9*(C:ℝ)*(e:ℝ)^2 := by
    exact_mod_cast lower
  simp only [vec, mul_pow, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_right he pos.le]

end BookMatrix.Affine
#print axioms BookMatrix.Affine.doubled_max
#print axioms BookMatrix.Affine.OrderWitness.real_bounds
