import OrdenAfinado

/-! # Lower bounds complementing Theorem 7

The first two statements apply to every colouring, in particular to witnesses
with s = 0 when available. The third uses a balanced regular witness of order
4a+1 (such as a Paley graph for suitable orders). It does not presume any
particular construction or an existence theorem for these witnesses.
-/

namespace BookMatrix.Sharpness

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A standard basis vector gives the squared operator-norm lower bound N−1. -/
theorem norm_lower (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (e : ℤ) (x : V) :
    ∃ v : V → ℝ, (∑ i, v i ^ 2) = 1 ∧
      (Fintype.card V : ℝ) - 1 ≤ ∑ i, (∑ j, (T e r i j : ℝ)*v j)^2 := by
  let v := fun i : V => if i = x then (1 : ℝ) else 0
  have hv : (∑ i, v i ^ 2) = 1 := by simp [v, ite_pow]
  refine ⟨v, hv, ?_⟩
  have hd : ∑ i, (T e r x i : ℝ) * (T e r i x : ℝ) =
      (Fintype.card V : ℝ) - 1 + (T e r x x : ℝ)^2 := by
    exact_mod_cast T_sq_diag e r hr x
  have ha (i : V) : (∑ j, (T e r i j : ℝ)*v j)^2 =
      (T e r x i : ℝ) * (T e r i x : ℝ) := by
    simp [v, mul_ite, T_symm e hr x i, pow_two]
  rw [sum_congr rfl (fun i _ => ha i), hd]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A singleton and the larger colour class in its neighbourhood.
The signed cut squared is at least (N−1)|X||Y|/2. -/
theorem cut_lower (r : V → V → Bool) (x : V) (hN : 2 ≤ Fintype.card V) :
    ∃ X Y : Finset V, X = {x} ∧ Disjoint X Y ∧ 0 < Y.card ∧
      Fintype.card V - 1 ≤ 2*Y.card ∧
      (∑ i ∈ X, ∑ j ∈ Y, s r i j)^2 = (Y.card : ℤ)^2 ∧
      ((Fintype.card V : ℤ) - 1) * (X.card * Y.card) ≤
        2*(∑ i ∈ X, ∑ j ∈ Y, s r i j)^2 := by
  let Z := univ.erase x
  let A := Z.filter (fun j => r x j = true)
  let B := Z.filter (fun j => ¬ r x j = true)
  have h : A.card + B.card = Fintype.card V-1 := by
    rw [show A.card+B.card = Z.card from card_filter_add_card_filter_not _]
    simp [Z]
  have choose : ∃ Y : Finset V, Y ⊆ Z ∧ Fintype.card V - 1 ≤ 2*Y.card ∧
      (∑ j ∈ Y, s r x j)^2 = (Y.card : ℤ)^2 := by
    by_cases hw : B.card ≤ A.card
    · refine ⟨A, filter_subset _ _, by omega, ?_⟩
      have c (j : V) (hj : j ∈ A) : s r x j = 1 := by
        obtain ⟨hj', hj''⟩ := mem_filter.mp hj
        simp [s, (ne_of_mem_erase hj').symm, hj'']
      rw [sum_congr rfl c]
      simp
    · refine ⟨B, filter_subset _ _, by omega, ?_⟩
      have c (j : V) (hj : j ∈ B) : s r x j = -1 := by
        obtain ⟨hj', hj''⟩ := mem_filter.mp hj
        simp [s, (ne_of_mem_erase hj').symm, hj'']
      rw [sum_congr rfl c]
      simp
  obtain ⟨Y, hY, hsize, hcut⟩ := choose
  refine ⟨{x}, Y, rfl, disjoint_singleton_left.mpr ?_, by omega, hsize, ?_, ?_⟩
  · intro hx
    exact (ne_of_mem_erase (hY hx)) rfl
  · rw [sum_singleton, hcut]
  · rw [sum_singleton, hcut, card_singleton]
    have h' : (Fintype.card V : ℤ)-1 ≤ 2*(Y.card : ℤ) := by omega
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg Y.card)]

/-- For a regular witness with signed degrees zero the shift j yields
δ²=j² and 2Nδ²=jM, M=(s+1)N. The range j≥a gives δ²≥M/10. -/
theorem degree_lower {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) (hj' : j ≤ 2*a+1)
    (r : V → V → Bool) (hN : Fintype.card V = 4*a+1)
    (hd : ∀ i, d r i = 0) (av : Avoids a (a+1) r) :
    let b := a+j
    let s := 2*j-1
    let M := ((s : ℤ)+1) * Fintype.card V
    Avoids a b r ∧ 2 ≤ Fintype.card V ∧ Fintype.card V+s = 2*(a+b) ∧
    s ≤ Fintype.card V ∧ ((b : ℤ)-a)^2 ≤ M ∧
    ∀ i, T ((b : ℤ)-a) r i i = j ∧
      2*(Fintype.card V : ℤ)*(T ((b : ℤ)-a) r i i)^2 = j*M ∧
      (a ≤ j → M ≤ 10*(T ((b : ℤ)-a) r i i)^2) := by
  dsimp only
  have hh : ((2*j-1 : ℕ) : ℤ)+1 = 2*(j : ℤ) := by omega
  rw [hh, show ((a+j : ℕ) : ℤ)-a = (j:ℤ) by omega]
  refine ⟨?_, by omega, by omega, by omega, ?_, ?_⟩
  · intro x y h
    exact ⟨(av x y h).1, fun hb => ((av x y h).2 hb).trans_le (by omega)⟩
  · have hjn : (j:ℤ) ≤ Fintype.card V := by omega
    nlinarith [mul_le_mul_of_nonneg_left hjn (Int.natCast_nonneg j)]
  · intro i
    rw [T_diag, hd i, zero_add]
    refine ⟨rfl, by ring, ?_⟩
    intro hja
    have hjn : (Fintype.card V : ℤ) ≤ 5*(j:ℤ) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hjn (Int.natCast_nonneg j)]

#print axioms norm_lower
#print axioms cut_lower
#print axioms degree_lower

end BookMatrix.Sharpness
