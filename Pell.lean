import PellFilters

/-! # Theorem 6. Feasibility at every prescribed excess

The theorem `family` proves all the arithmetic constraints for each admissible
pair of indices. The theorem `infinitely_many` records the infinitude of *orders*,
hence also of parameter quadruples. Neither theorem asserts graph existence.
-/

namespace BookMatrix.Pell
set_option maxHeartbeats 1000000

private theorem feasible_eq {c N k t μ : ℤ} (hk : 2*k = N-1-t)
    (hm : 4*μ = N-c) (ht : N-1+t^2 = c*(N-1)) :
    k*(k-(μ-t-1)-1) = (N-k-1)*μ := by
  have h : 4*(k*(k-(μ-t-1)-1) - (N-k-1)*μ) =
      (2*k)*(2*k+2*t) - (N-1)*(4*μ) := by ring
  rw [hk, hm] at h
  linarith only [h, ht]

private theorem trace_zero {c v w : ℤ} {p : Params} (F : Formulas c v w p) :
    p.k+p.f*p.θ+p.g*p.τ = 0 := by
  have hN : v*p.z = p.N := by rw [F.z_eq, F.order_eq]; ring
  have hs : p.f+p.g = p.N-1 := by linarith only [F.f_eq, F.g_eq, hN]
  have hd : p.f-p.g = v*p.t := by linarith only [F.f_eq, F.g_eq]
  have hr : p.θ+p.τ = -p.t-1 := by linarith only [F.θ_eq, F.τ_eq]
  have ht : p.θ-p.τ = p.z := by linarith only [F.θ_eq, F.τ_eq]
  have h : 2*(p.k+p.f*p.θ+p.g*p.τ) =
      2*p.k + (p.f+p.g)*(p.θ+p.τ) + (p.f-p.g)*(p.θ-p.τ) := by ring
  rw [F.k_eq, hs, hr, hd, ht] at h
  linarith only [h, congrArg (· * p.t) hN]

theorem valid_of_pell {c v w : ℤ} {p : Params} (F : Formulas c v w p)
    (hp : c*v^2 - (c-1)*w^2 = 1) (hc : 2 ≤ c)
    (hv : 9 ≤ v) (hvc : 4*c-3 ≤ v) (hw : 7 ≤ w) : Valid c p := by
  have he : p.N-1 = (c-1)*w^2 := by rw [F.order_eq]; linarith only [hp]
  have hrow : p.N-1+p.t^2 = c*(p.N-1) := by rw [F.t_eq, he]; ring
  have hpos : 0 < c-1 := by omega
  have ht : 0 < p.t := by rw [F.t_eq]; positivity
  have hμt : 0 < p.μ-p.t := by
    have h1 : 0 < w^2-4*w-1 := by nlinarith
    linarith only [mul_pos hpos h1, F.t_eq, F.μ_eq, he]
  have hμk : p.μ < p.k := by
    have h1 : 0 < (w-1)^2 := by nlinarith
    linarith only [mul_pos hpos h1, F.μ_eq, F.k_eq, he, F.t_eq]
  have hN : v*p.z = p.N := by rw [F.z_eq, F.order_eq]; ring
  obtain ⟨hr, hs, hg, hfg, hlow⟩ := multiplicity_lower F hp hc hv hw
  obtain ⟨h1,h2⟩ := krein_bounds F hp hc hv hw
  unfold slack at h1 h2
  have ha := absolute_bound hvc hv hlow
  have hb := absolute_bound (m := p.f) hvc hv (by omega)
  rw [← F.order_eq] at ha hb
  have hk := F.k_eq
  have hm := F.μ_eq
  have a := F.a_eq
  have b := F.b_eq
  have l := F.lam_eq
  exact {
    k_eq := hk
    μ_eq := hm
    a_eq := a
    b_eq := b
    lam_eq := l
    a_pos := by omega
    ab := by omega
    k_pos := by omega
    k_lt := by omega
    row := hrow
    gap := by omega
    excess := by omega
    lam_ge := by omega
    μ_pos := by omega
    μ_lt := hμk
    b_eq_graph := by omega
    feasible := by rw [l, a]; exact feasible_eq hk hm hrow
    θ_eq := F.θ_eq
    τ_eq := F.τ_eq
    signs := ⟨hr, hs⟩
    roots_sum := by linarith only [F.θ_eq, F.τ_eq, l, a]
    roots_mul := product_identity F hp
    multiplicities := ⟨hg, hfg, by linarith only [F.f_eq, F.g_eq, hN]⟩
    trace_eq := trace_zero F
    krein₁ := sub_nonneg.mp h1
    krein₂ := sub_nonneg.mp h2
    absolute_f := hb
    absolute_g := ha
  }

/-- All conclusions on admissible parameters in Theorem 6. -/
theorem family {c : ℤ} {n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (h : c ≠ 2 ∨ n ≠ 1) :
    Valid c (params c n) := by
  obtain ⟨hv, hvc, hw⟩ := bounds hc hn h
  exact valid_of_pell (formulas c n) (pell_eq c n) hc hv hvc hw

/-- Infinitely many distinct admissible orders for every c ≥ 2. -/
theorem infinitely_many {c : ℤ} (hc : 2 ≤ c) :
    {N : ℤ | ∃ n : ℕ, 1 ≤ n ∧ (c ≠ 2 ∨ n ≠ 1) ∧ (params c n).N = N ∧
       Valid c (params c n)}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => (params c (i+2)).N)
  · intro i j he
    have h : i+2 = j+2 := (order_strict hc).injective he
    omega
  · intro i
    exact ⟨i+2, by omega, Or.inr (by omega), rfl, family hc (by omega) (Or.inr (by omega))⟩

/-- The excluded pair (2,1) fails the absolute bound. -/
theorem excluded :
    let p := params 2 1
    p.N = 50 ∧ p.k = 21 ∧ p.lam = 4 ∧ p.μ = 12 ∧ p.g*(p.g+3) < 2*p.N := by
  decide

#print axioms family
#print axioms infinitely_many
#print axioms excluded

end BookMatrix.Pell
