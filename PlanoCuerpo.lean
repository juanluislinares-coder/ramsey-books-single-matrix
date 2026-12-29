import PlanoOrden
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Option

/-! # The actual affine planes over finite fields -/

open Finset BigOperators
namespace BookMatrix.Affine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- For a finite slope, return the vertical intercept. For the vertical
direction, return the first coordinate. -/
def intercept (u : Option K) (x : K × K) : K :=
  match u with
  | none => x.1
  | some m => x.2 - m*x.1

def fieldLine (u : Option K) (x : K × K) : Finset (K × K) :=
  univ.filter (fun y => intercept u y = intercept u x)

theorem mem_fieldLine (u : Option K) (x y : K × K) :
    y ∈ fieldLine u x ↔ intercept u y = intercept u x := by
  simp [fieldLine]

theorem fieldLine_size (u : Option K) (x : K × K) :
    (fieldLine u x).card = Fintype.card K := by
  cases u with
  | none =>
    let e : K ↪ K × K := ⟨fun t => (x.1,t),fun _ _ h => congrArg Prod.snd h⟩
    have eq : fieldLine none x = univ.map e := by
      ext y
      simp only [mem_fieldLine, mem_map, mem_univ, true_and]
      constructor
      · intro h
        exact ⟨y.2,Prod.ext h.symm rfl⟩
      · rintro ⟨t,rfl⟩
        rfl
    rw [eq, card_map, card_univ]
  | some m =>
    let e : K ↪ K × K :=
      ⟨fun t => (t,intercept (some m) x + m*t),fun _ _ h => congrArg Prod.fst h⟩
    have eq : fieldLine (some m) x = univ.map e := by
      ext y
      simp only [mem_fieldLine, mem_map, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨y.1,Prod.ext rfl ?_⟩
        change intercept (some m) x + m*y.1 = y.2
        rw [← h]
        simp [intercept]
      · rintro ⟨t,rfl⟩
        simp [e,intercept]
    rw [eq, card_map, card_univ]

theorem fieldLine_direction (x y : K × K) (h : x ≠ y) :
    ∃! u, y ∈ fieldLine u x := by
  simp only [mem_fieldLine]
  by_cases vert : y.1 = x.1
  · refine ⟨none,vert,?_⟩
    rintro (_ | m) eq
    · rfl
    · simp [intercept,vert] at eq
      exact (h (Prod.ext vert.symm eq.symm)).elim
  · have ne := sub_ne_zero.mpr vert
    refine ⟨some ((y.2-x.2)/(y.1-x.1)),?_,?_⟩
    · change y.2 - _*y.1 = x.2 - _*x.1
      field_simp
      ring
    · rintro (_ | m) eq
      · exact (vert eq).elim
      · apply congrArg some
        rw [eq_div_iff ne]
        simp only [intercept] at eq
        linear_combination -eq

omit [Fintype K] [DecidableEq K] in
theorem fieldLine_meeting (u v : Option K) (ne : u ≠ v) (c d : K) :
    ∃! z : K × K, intercept u z = c ∧ intercept v z = d := by
  rcases u with _ | m <;> rcases v with _ | n
  · exact (ne rfl).elim
  · refine ⟨(c,d+n*c), by simp [intercept], ?_⟩
    rintro ⟨x,y⟩ ⟨h₁,h₂⟩
    simp only [intercept] at h₁ h₂
    exact Prod.ext h₁ (show y = d+n*c by rw [← h₁]; exact sub_eq_iff_eq_add.mp h₂)
  · refine ⟨(d,c+m*d), by simp [intercept], ?_⟩
    rintro ⟨x,y⟩ ⟨h₁,h₂⟩
    simp only [intercept] at h₁ h₂
    exact Prod.ext h₂ (show y = c+m*d by rw [← h₂]; exact sub_eq_iff_eq_add.mp h₁)
  · have diff := sub_ne_zero.mpr (show m ≠ n from fun h => ne (congrArg some h))
    let t := (d-c)/(m-n)
    have eq : t * (m-n) = d-c := (eq_div_iff diff).mp rfl
    refine ⟨(t,c+m*t),?_,?_⟩
    · simp only [intercept]
      constructor
      · ring
      · linear_combination eq
    · rintro ⟨x,y⟩ ⟨h₁,h₂⟩
      simp only [intercept] at h₁ h₂
      have xt : x = t := by
        apply (eq_div_iff diff).mpr
        linear_combination h₂ - h₁
      refine Prod.ext xt (show y = c+m*t from ?_)
      rw [← xt]
      exact sub_eq_iff_eq_add.mp h₁

/-- No existence assumption about affine planes is needed over a finite field. -/
def fieldPlane (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Plane (K × K) (Option K) (Fintype.card K) where
  line := fieldLine
  points := by rw [Fintype.card_prod,pow_two]
  dirs := Fintype.card_option
  size := fieldLine_size
  through u x := (mem_fieldLine u x x).mpr rfl
  parallel u x y h := by
    ext z
    rw [mem_fieldLine, mem_fieldLine, (mem_fieldLine u x y).mp h]
  direction := fieldLine_direction
  meet u v ne x y := by
    obtain ⟨z,hz,unique⟩ := fieldLine_meeting u v ne (intercept u x) (intercept v y)
    refine card_eq_one.mpr ⟨z,?_⟩
    ext w
    rw [mem_inter,mem_fieldLine,mem_fieldLine,mem_singleton]
    exact ⟨unique w,fun h => h.symm ▸ hz⟩

/-- In particular, this is an actual family of avoiding colourings,
of order 2q² for q the cardinality of any odd finite field. -/
theorem field_all_slacks (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Odd (Fintype.card K)) (s₀ : ℕ)
    (s14 : 14 ≤ s₀) (sN : s₀ ≤ 2*(Fintype.card K)^2) :
    OrderWitness (K × K) s₀ 4 := by
  have two : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have three : 3 ≤ Fintype.card K := by obtain ⟨k,hk⟩ := hq; omega
  exact all_slacks (fieldPlane K) hq three s₀ s14 sN

/-- Arbitrarily large orders for which the cut and the norm are witnessed
at every permitted slack between 14 and N. -/
theorem unbounded_orders (L : ℕ) :
    ∃ (p : ℕ) (X : Type) (f : Fintype X) (de : DecidableEq X),
      p.Prime ∧ p ≥ 3 ∧ p ≥ L ∧ @Fintype.card X f = p^2 ∧
      ∀ s₀ : ℕ, 14 ≤ s₀ → s₀ ≤ 2*p^2 → @OrderWitness X f de s₀ 4 := by
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (L+3)
  haveI : Fact p.Prime := ⟨prime⟩
  have odd : Odd p := prime.odd_of_ne_two (by omega)
  refine ⟨p,ZMod p × ZMod p,inferInstance,inferInstance,prime,by omega,by omega,?_,?_⟩
  · rw [Fintype.card_prod, ZMod.card, pow_two]
  · intro s₀ s14 sN
    apply field_all_slacks (ZMod p) _ s₀ s14
    · rw [ZMod.card]; exact sN
    · rw [ZMod.card]; exact odd

end BookMatrix.Affine
#print axioms BookMatrix.Affine.field_all_slacks
#print axioms BookMatrix.Affine.unbounded_orders
