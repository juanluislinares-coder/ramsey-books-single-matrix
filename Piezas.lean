import MatrizUnica3

set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # The cut law and the pieces theorem
`u i j` is the number of missing pages of the edge `ij`. Join two points when `u i j > 0`.
The law gives the total missing across any cut; the theorem lists the possible shapes of the graph of missing pages. -/
namespace BookMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Missing pages of the edge `ij` (zero on the diagonal). -/
def u (a b : ℕ) (r : V → V → Bool) (i j : V) : ℤ :=
  if i = j then 0 else if r i j then (a:ℤ) - 1 - redPages r i j else (b:ℤ) - 1 - bluePages r i j

/-- What the point `i` sees of the set `X`: the sum of row `i` of `T` over `X`. -/
def see (e : ℤ) (r : V → V → Bool) (X : Finset V) (i : V) : ℤ := ∑ j ∈ X, T e r i j

theorem see_add_compl (e : ℤ) (r : V → V → Bool) (X : Finset V) (i : V) :
    see e r X i + see e r Xᶜ i = 2 * d r i + e := by
  unfold see; rw [sum_add_sum_compl, T_row, T_diag]; ring

/-- **The cut law**, for every coloring and every set of points. -/
theorem cut_law (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (X : Finset V) :
    ∑ i, see ((b:ℤ) - a) r X i * see ((b:ℤ) - a) r Xᶜ i
      = (2 * ((a:ℤ) + b) - Fintype.card V) * (X.card * Xᶜ.card) - 4 * ∑ i ∈ X, ∑ j ∈ Xᶜ, u a b r i j := by
  have e1 : ∑ k, see ((b:ℤ) - a) r X k * see ((b:ℤ) - a) r Xᶜ k
      = ∑ i ∈ X, ∑ j ∈ Xᶜ, ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j := by
    unfold see
    rw [sum_congr rfl (fun k _ => sum_mul_sum X Xᶜ _ _), sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [T_symm _ hr k i]
  have e2 : ∀ i ∈ X, ∀ j ∈ Xᶜ, ∑ k, T ((b:ℤ) - a) r i k * T ((b:ℤ) - a) r k j
      = (2 * ((a:ℤ) + b) - Fintype.card V) - 4 * u a b r i j := by
    intro i iX j jX
    have ij : i ≠ j := fun h => (mem_compl.1 jX) (h ▸ iX)
    rw [gram a b r hr i j ij, u, if_neg ij]
  rw [e1, sum_congr rfl (fun i iX => sum_congr rfl (fun j jX => e2 i iX j jX))]
  simp only [sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul]
  ring

omit [DecidableEq V] in
theorem mem_two {z ε : ℤ} (_h : ε = 1 ∨ ε = -1) (hz : z * (ε - z) = 0) : z = 0 ∨ z = ε := by
  rcases mul_eq_zero.1 hz with h | h
  · exact Or.inl h
  · right; linarith

/-- If nothing is missing across the cut, every point sees `X` as `0` or as the whole. -/
theorem closed_sees (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε) (X : Finset V)
    (cl : ∀ i ∈ X, ∀ j ∈ Xᶜ, u a b r i j = 0) (i : V) :
    see ((b:ℤ) - a) r X i = 0 ∨ see ((b:ℤ) - a) r X i = ε := by
  have L := cut_law a b r hr X
  rw [sum_congr rfl (fun i iX => sum_congr rfl (fun j jX => cl i iX j jX)), cV] at L
  simp only [sum_const_zero, mul_zero, sub_zero] at L
  rw [show (2 * ((a:ℤ) + b) - ((2 * (a + b) : ℕ) : ℤ)) = 0 by push_cast; ring, zero_mul] at L
  have c : ∀ i, see ((b:ℤ) - a) r Xᶜ i = ε - see ((b:ℤ) - a) r X i := fun i => by
    have := see_add_compl ((b:ℤ) - a) r X i; rw [Y] at this; linarith
  have np : ∀ i ∈ (univ : Finset V), see ((b:ℤ) - a) r X i * see ((b:ℤ) - a) r Xᶜ i ≤ 0 := by
    intro i _
    rw [c]
    generalize see ((b:ℤ) - a) r X i = z
    rcases he with h | h <;> subst h
    · rcases le_or_gt z 0 with h | h <;> nlinarith
    · rcases lt_or_ge z 0 with h | h <;> nlinarith
  have z := (sum_eq_zero_iff_of_nonpos np).1 L i (mem_univ i)
  rw [c] at z
  exact mem_two he z

/-- Parity of what a point sees. -/
theorem see_parity (e : ℤ) (r : V → V → Bool) (X : Finset V) (i : V) (ev : Even (T e r i i)) :
    Even (see e r X i + X.card + if i ∈ X then 1 else 0) := by
  have od : ∀ j, j ≠ i → Even (T e r i j + 1) := by
    intro j h
    rw [T_off e r (Ne.symm h)]; unfold s; rw [if_neg (Ne.symm h)]
    split_ifs <;> decide
  unfold see
  rw [show (X.card : ℤ) = ∑ j ∈ X, (1:ℤ) by simp, ← sum_add_distrib]
  by_cases h : i ∈ X
  · rw [if_pos h, ← add_sum_erase X _ h]
    have : Even (∑ x ∈ X.erase i, (T e r i x + 1)) := by
      refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero ?_
      intro x hx; exact od x (ne_of_mem_erase hx)
    obtain ⟨p, hp⟩ := this; obtain ⟨q, hq⟩ := ev
    exact ⟨p + q + 1, by linarith⟩
  · rw [if_neg h, add_zero]
    refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero ?_
    intro x hx; exact od x (fun hh => h (hh ▸ hx))

/-- **The pieces theorem.** `2(a+b)` points, no red `B_a`, no blue `B_b`, every row of `T` adding `ε = ±1`.
    If `X` is a union of pieces (nothing is missing between `X` and the rest), then either `X` has an even number of
    points and `T·1_X = ε·1_X`, or `X` is exactly half of the points, `a+b` is odd, and `T·1_X = ε·1_{Xᶜ}`. -/
theorem pieces (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + b))
    (ε : ℤ) (he : ε = 1 ∨ ε = -1) (Y : ∀ i, 2 * d r i + ((b:ℤ) - a) = ε) (X : Finset V)
    (cl : ∀ i ∈ X, ∀ j ∈ Xᶜ, u a b r i j = 0) :
    (Even X.card ∧ ∀ i, see ((b:ℤ) - a) r X i = if i ∈ X then ε else 0) ∨
    (Odd X.card ∧ X.card = a + b ∧ ∀ i, see ((b:ℤ) - a) r X i = if i ∈ X then 0 else ε) := by
  have two := closed_sees a b r hr cV ε he Y X cl
  have dodd : ∀ i, Odd (d r i) := by
    intro i
    have h : Even (∑ j ∈ univ.erase i, (s r i j + 1)) := by
      refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero ?_
      intro j hj; unfold s; rw [if_neg (Ne.symm (ne_of_mem_erase hj))]; split_ifs <;> decide
    rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ, cV] at h
    have e : ∑ j ∈ univ.erase i, s r i j = d r i := by
      unfold d; rw [← add_sum_erase univ _ (mem_univ i), s_diag, zero_add]
    rw [e] at h
    have ab : 1 ≤ 2 * (a + b) := by rw [← cV]; exact Fintype.card_pos_iff.2 ⟨i⟩
    obtain ⟨p, hp⟩ := h
    refine ⟨p - (a + b), ?_⟩
    simp only [nsmul_eq_mul, mul_one] at hp
    rw [Nat.cast_sub ab] at hp; push_cast at hp; linarith
  have ev : ∀ i, Even (T ((b:ℤ) - a) r i i) := by
    intro i
    rw [T_diag]
    obtain ⟨p, hp⟩ := dodd i
    have := Y i
    rcases he with h | h <;> subst h
    · exact ⟨-p, by linarith⟩
    · exact ⟨-p - 1, by linarith⟩
  have par := fun i => see_parity ((b:ℤ) - a) r X i (ev i)
  have oε : ¬ Even ε := by rcases he with h | h <;> subst h <;> decide
  rcases Nat.even_or_odd X.card with hX | hX
  · left
    refine ⟨hX, fun i => ?_⟩
    have p := par i
    have hX' : Even (X.card : ℤ) := by exact_mod_cast hX
    by_cases h : i ∈ X
    · rw [if_pos h] at p ⊢
      rcases two i with z | z
      · exfalso; rw [z, zero_add] at p
        exact absurd ((Int.even_add.1 p).1 hX') (by decide)
      · exact z
    · rw [if_neg h, add_zero] at p; rw [if_neg h]
      rcases two i with z | z
      · exact z
      · exfalso; rw [z] at p; exact oε ((Int.even_add.1 p).2 hX')
  · right
    have hX' : ¬ Even (X.card : ℤ) := by rw [Int.not_even_iff_odd]; exact_mod_cast hX
    have form : ∀ i, see ((b:ℤ) - a) r X i = if i ∈ X then 0 else ε := by
      intro i
      have p := par i
      by_cases h : i ∈ X
      · rw [if_pos h] at p ⊢
        rcases two i with z | z
        · exact z
        · exfalso; rw [z] at p
          have q := Int.even_add.1 p
          have : Even (ε + (X.card : ℤ)) := by
            rw [Int.even_add]; exact ⟨fun k => absurd k oε, fun k => absurd k hX'⟩
          exact absurd (q.1 this) (by decide)
      · rw [if_neg h, add_zero] at p; rw [if_neg h]
        rcases two i with z | z
        · exfalso; rw [z, zero_add] at p; exact hX' p
        · exact z
    refine ⟨hX, ?_, form⟩
    -- the total seen: summing over the points in two ways
    have t1 : ∑ i, see ((b:ℤ) - a) r X i = ε * X.card := by
      unfold see; rw [sum_comm]
      have : ∀ j ∈ X, ∑ i, T ((b:ℤ) - a) r i j = ε := by
        intro j _
        rw [sum_congr rfl (fun i _ => T_symm _ hr i j), T_row, T_diag]; have := Y j; linarith
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    have t2 : ∑ i, see ((b:ℤ) - a) r X i = ε * (Fintype.card V - X.card) := by
      rw [sum_congr rfl (fun i _ => form i), sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      rw [show (univ.filter fun i => i ∉ X) = Xᶜ by ext; simp, card_compl, Nat.cast_sub (card_le_univ X)]; ring
    rw [t1, cV] at t2
    push_cast at t2
    rcases he with h | h <;> subst h <;> (have : (X.card : ℤ) = a + b := by linarith) <;> exact_mod_cast this

/-- **Odd halves need odd `n`.** For `b = a + 1`, an odd union of pieces forces `a` to be even (`n = a + 1` odd). -/
theorem halves_parity (a : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (cV : Fintype.card V = 2 * (a + (a + 1)))
    (reg : ∀ i, d r i = -1) (X : Finset V) (cl : ∀ i ∈ X, ∀ j ∈ Xᶜ, u a (a + 1) r i j = 0) (od : Odd X.card) :
    Even a := by
  have Y : ∀ i, 2 * d r i + (((a + 1 : ℕ):ℤ) - a) = -1 := fun i => by rw [reg]; push_cast; ring
  rcases pieces a (a + 1) r hr cV (-1) (Or.inr rfl) Y X cl with ⟨h, _⟩ | ⟨_, c, f⟩
  · exact absurd h (Nat.not_even_iff_odd.2 od)
  -- inside `X` the red graph has degree `a` on `2a+1` points
  let R := fun i j => if i ≠ j ∧ r i j = true then (1:ℤ) else 0
  have deg : ∀ i ∈ X, ∑ j ∈ X, R i j = a := by
    intro i iX
    have h := f i
    rw [if_pos iX] at h
    have t : ∀ j ∈ X, 2 * R i j = T (((a + 1 : ℕ):ℤ) - a) r i j + 1 - if i = j then 1 else 0 := by
      intro j _
      by_cases h : i = j
      · subst h; rw [T_diag, reg]; simp [R]
      · rw [T_off _ r h]; unfold s; simp only [R, h, if_false, ne_eq, not_false_eq_true, true_and]
        cases r i j <;> norm_num
    have q : 2 * ∑ j ∈ X, R i j = 2 * a := by
      rw [mul_sum, sum_congr rfl t, sum_sub_distrib, sum_add_distrib, sum_ite_eq, if_pos iX]
      unfold see at h; rw [h, sum_const, c]; simp; ring
    linarith
  have tot : ∑ i ∈ X, ∑ j ∈ X, R i j = (2 * a + 1) * a := by
    rw [sum_congr rfl deg, sum_const, c, nsmul_eq_mul]; push_cast; ring
  have even_tot : Even (∑ i ∈ X, ∑ j ∈ X, R i j) := by
    have sy : ∀ i j, R i j = R j i := fun i j => by simp only [R, hr i j, ne_comm]
    have z2 : ((∑ i ∈ X, ∑ j ∈ X, R i j : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [← sum_product']
      refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p _; simp only; rw [sy p.2 p.1]; exact CharTwo.add_self_eq_zero _
      · intro p _ hp he
        have : p.1 = p.2 := (Prod.ext_iff.1 he).2
        apply hp; simp [R, this]
      · intro p hp; rw [mem_product] at hp ⊢; exact ⟨hp.2, hp.1⟩
      · intro p _; rfl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 z2 |> even_iff_two_dvd.2
  rw [tot] at even_tot
  rcases Int.even_mul.1 even_tot with h | h
  · exact absurd h (by rw [Int.not_even_iff_odd]; exact ⟨a, by ring⟩)
  · exact_mod_cast h

end BookMatrix

#print axioms BookMatrix.cut_law
#print axioms BookMatrix.pieces
#print axioms BookMatrix.halves_parity
