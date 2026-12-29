import PlanoDoble
import Mathlib.Data.Nat.Find

/-!
# Lower bounds for the doubled plane

Every admissible slack from 14 to N can be covered, by retaining the
largest available even direction sum. Equality of the slack itself is
only asserted at the discrete levels 2(r²+2r−1).
-/
open Finset BigOperators
namespace BookMatrix.Affine

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
variable {q : ℕ} (P : Plane X D q)

include P in
theorem sign_choice (hq : Odd q) (r : ℕ) (hr : Even r) (rq : r < q) :
    ∃ σ : D → ℤ, (∀ u, σ u = 1 ∨ σ u = -1) ∧ ∑ u, σ u = (r:ℤ) := by
  obtain ⟨m, hm⟩ := hq
  obtain ⟨n, hn⟩ := hr
  have card : m+n+1 ≤ (univ : Finset D).card := by rw [card_univ,P.dirs]; omega
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq card
  refine ⟨fun u => (if u ∈ S then 2 else 0) - (1:ℤ),?_,?_⟩
  · intro u; dsimp only; split_ifs <;> norm_num
  · rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hs, card_univ, P.dirs]
    push_cast
    omega

/-- The exact slack obtained for a fixed direction sum. -/
def level (r : ℕ) : ℤ := 2*((r:ℤ)^2+2*r-1)

theorem book_size (hq : Odd q) (r : ℕ) (hr : Even r) (r2 : 2 ≤ r) :
    ∃ a : ℕ, 1 ≤ a ∧ 4*(a:ℤ) = 2*(q:ℤ)^2 + level r := by
  obtain ⟨m, rfl⟩ := hq
  obtain ⟨n, rfl⟩ := hr
  refine ⟨2*(m*m+m+n*n+n),?_,?_⟩
  · omega
  · unfold level
    push_cast
    ring

theorem select_level (hq : Odd q) (q3 : 3 ≤ q) (s : ℕ)
    (s14 : 14 ≤ s) (sN : s ≤ 2*q^2) :
    ∃ r : ℕ, Even r ∧ 2 ≤ r ∧ r < q ∧ level r ≤ (s:ℤ) ∧
      (s:ℤ)+1 ≤ 4*(level r+1) := by
  let good (i : ℕ) := Even i ∧ 2 ≤ i ∧ i < q ∧ level i ≤ (s:ℤ)
  have init : good 2 := by
    refine ⟨⟨1,rfl⟩,le_rfl,by omega,?_⟩
    norm_num [level]
    omega
  letI : DecidablePred good := fun i => by unfold good; infer_instance
  let r := Nat.findGreatest good q
  have pg : good r := Nat.findGreatest_spec (show 2 ≤ q by omega) init
  obtain ⟨even,r2,rq,low⟩ := pg
  refine ⟨r,even,r2,rq,low,?_⟩
  obtain ⟨m, hm⟩ := hq
  obtain ⟨n, hn⟩ := even
  have rr : (2:ℤ) ≤ r := by omega
  by_cases next : r+2 < q
  · have fail : ¬ good (r+2) :=
      Nat.findGreatest_is_greatest (P:=good) (show r < r+2 by omega) next.le
    have l : (s:ℤ) < level (r+2) := lt_of_not_ge (fun h =>
      fail ⟨⟨n+1,by omega⟩,by omega,next,h⟩)
    unfold level at *
    push_cast at l
    nlinarith
  · have last : (q:ℤ) = r+1 := by omega
    have upper : (s:ℤ) ≤ 2*(q:ℤ)^2 := by exact_mod_cast sN
    rw [last] at upper
    unfold level
    nlinarith

private theorem numerical (q r s : ℕ) (C : ℤ) (c0 : 0 ≤ C) (r2 : 2 ≤ r) (rq : r < q)
    (high : (s:ℤ)+1 ≤ C*(level r+1)) :
    ((s:ℤ)+1)*(2*(q:ℤ)^2) ≤ 36*C * ((r:ℤ)*(q-1)-1)^2 ∧
    ((s:ℤ)+1)*(2*(q:ℤ)^2) ≤ 9*C * (2*(r:ℤ)*(q-1))^2 := by
  have q3 : (3:ℤ) ≤ q := by omega
  have r2' : (2:ℤ) ≤ r := by omega
  have cmp : ((r:ℤ)+1)*q ≤ 3*((r:ℤ)*(q-1)-1) := by
    nlinarith [mul_nonneg (show 0 ≤ 2*(r:ℤ)-1 by omega) (show 0 ≤ (q:ℤ)-3 by omega)]
  have a0 : 0 ≤ ((r:ℤ)+1)*q := by positivity
  have b0 : 0 ≤ (r:ℤ)*(q-1)-1 := by linarith
  have h₁ : (s:ℤ)+1 ≤ 2*C*((r:ℤ)+1)^2 := by unfold level at high; nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*(q:ℤ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 cmp 2) c0
  have h₄ : ((s:ℤ)+1)*(2*(q:ℤ)^2) ≤ 36*C * ((r:ℤ)*(q-1)-1)^2 := by
    linarith
  exact ⟨h₄,by linarith [mul_nonneg c0 b0]⟩

/-- A witness to sharp order in both the cut and operator bounds. Since
contrast takes values ±1, the displayed eigenvector is nonzero. The cut
is balanced, with both sides containing exactly N/2 vertices. -/
def OrderWitness (X : Type) [Fintype X] [DecidableEq X] (s₀ : ℕ) (C : ℤ) : Prop :=
  ∃ (a : ℕ) (col : Bool × X → Bool × X → Bool) (e : ℤ),
    1 ≤ a ∧ 2*(a+a) ≤ Fintype.card (Bool × X) + s₀ ∧
    (C = 1 → 2*(a+a) = Fintype.card (Bool × X) + s₀) ∧
    2 ≤ Fintype.card (Bool × X) ∧ s₀ ≤ Fintype.card (Bool × X) ∧
    (∀ x y, col x y = col y x) ∧ Avoids a a col ∧
    (∀ x, contrast x = 1 ∨ contrast (X:=X) x = -1) ∧
    (∀ x, ∑ y, T 0 col x y * contrast y = e * contrast x) ∧
    ((s₀:ℤ)+1) * Fintype.card (Bool × X) ≤ 9*C*e^2 ∧
    Disjoint (side X true) (side X false) ∧
    7 * (((s₀:ℤ)+1) * Fintype.card (Bool × X)) *
      ((side X true).card * (side X false).card) ≤
    252*C * (∑ x ∈ side X true, ∑ y ∈ side X false, s col x y)^2

include P in
theorem witness_of_level (hq : Odd q) (r : ℕ) (hr : Even r)
    (r2 : 2 ≤ r) (rq : r < q) (s₀ : ℕ) (C : ℤ) (c0 : 0 ≤ C)
    (sN : s₀ ≤ 2*q^2) (lo : level r ≤ (s₀:ℤ)) (hi : (s₀:ℤ)+1 ≤ C*(level r+1)) :
    OrderWitness X s₀ C := by
  obtain ⟨σ,pm,sr⟩ := sign_choice P hq r hr rq
  obtain ⟨a,h1,hsize⟩ := book_size hq r hr r2
  obtain ⟨col,sy,av,eq⟩ := doubled_avoids P σ pm r sr (by omega) (by omega) a hsize
  obtain ⟨hcut,he⟩ := numerical q r s₀ C c0 r2 rq hi
  have n : Fintype.card (Bool × X) = 2*q^2 := by
    rw [Fintype.card_prod,Fintype.card_bool,P.points]
  have ni : (Fintype.card (Bool × X) : ℤ) = 2*(q:ℤ)^2 := by exact_mod_cast n
  have nn : 2 ≤ Fintype.card (Bool × X) := by rw [n]; nlinarith
  refine ⟨a,col,2*(r:ℤ)*(q-1),h1,by omega,?_,nn,by omega,sy,av,?_,?_,?_,
    side_disjoint X,?_⟩
  · intro hc
    rw [hc,one_mul] at hi
    omega
  · intro x
    unfold contrast
    split_ifs <;> simp
  · intro x
    simp only [eq]
    exact doubled_contrast P σ r sr x
  · rw [ni]
    exact he
  · rw [ni, side_size, side_size, P.points, doubled_cut P σ r sr col eq]
    push_cast
    have h := mul_le_mul_of_nonneg_right hcut (show 0 ≤ (q:ℤ)^4 by positivity)
    linarith

include P in
/-- At every even direction sum, the exact level has cut ratio at least
1 / √252 = 1 / (3√28) relative to the upper bound. -/
theorem exact_order (hq : Odd q) (r : ℕ) (hr : Even r) (r2 : 2 ≤ r) (rq : r < q) :
    OrderWitness X (level r).toNat 1 := by
  have r' : (2:ℤ) ≤ r := by omega
  have rq' : (r:ℤ) + 1 ≤ q := by omega
  have lo : 0 ≤ level r := by unfold level; nlinarith
  have hi : level r ≤ 2*(q:ℤ)^2 := by unfold level; nlinarith
  have t : ((level r).toNat:ℤ) = level r := Int.toNat_of_nonneg lo
  apply witness_of_level P hq r hr r2 rq _ _ (by norm_num)
  · have hi' : level r ≤ ((2*q^2:ℕ):ℤ) := by push_cast; exact hi
    omega
  · omega
  · rw [one_mul]; omega

include P in
/-- Every slack between 14 and N, with cut ratio at least 1 / (6√28).
One need not falsely claim that each slack is realised with equality. -/
theorem all_slacks (hq : Odd q) (q3 : 3 ≤ q) (s₀ : ℕ)
    (s14 : 14 ≤ s₀) (sN : s₀ ≤ 2*q^2) :
    OrderWitness X s₀ 4 := by
  obtain ⟨r,hr,r2,rq,lo,hi⟩ := select_level hq q3 s₀ s14 sN
  exact witness_of_level P hq r hr r2 rq _ _ (by norm_num) sN lo hi

end BookMatrix.Affine
#print axioms BookMatrix.Affine.exact_order
#print axioms BookMatrix.Affine.all_slacks
