import PellRec

/-! # Both Krein inequalities and the absolute bound

The second slack is obtained by replacing v by −v, which swaps the roots
and their multiplicities. No division by an unknown quantity is used.
-/

namespace BookMatrix.Pell
set_option maxHeartbeats 1200000

/-- Four times the product of the two roots. -/
theorem product_identity {c v w : ℤ} {p : Params}
    (F : Formulas c v w p) (hp : c*v^2 - (c-1)*w^2 = 1) :
    p.θ*p.τ = p.μ-p.k := by
  have h : p.z^2 - p.t^2 = p.N+c-1 := by
    rw [F.z_eq, F.t_eq, F.order_eq]
    linear_combination (c-1)*hp
  have he : 4*(p.θ*p.τ) = (p.z-p.t-1)*(-(p.z+p.t+1)) := by
    rw [← F.θ_eq, ← F.τ_eq]
    ring
  linarith only [he, F.μ_eq, F.k_eq, h]

private theorem factor {c v t k r s m : ℤ}
    (ht : t^2 = (c-1)*(c*v^2-1)) (hk : 2*k = c*v^2-1-t)
    (hr : 2*r = c*v-t-1) (hs : 2*s = -(c*v+t+1))
    (hm : 2*m = v*(c*v+t)-1) (hp : 2*(k+r+2*r*s) = c*v-c) :
    8*slack k r s = c^2*v*(v-1)*(4*m-v^2-3) := by
  calc
    8*slack k r s = (2*k+2*r)*(2*s+2)^2 - 2*(2*r+2)*(2*(k+r+2*r*s)) := by
      unfold slack
      ring
    _ = c^2*v*(v-1)*(4*m-v^2-3) := by
      rw [hp, hk, hr, hs, show 4*m = 2*(2*m) by ring, hm]
      linear_combination (-2*t+c*v^2-3*c*v+2)*ht

/-- The two exact factorizations (19), with denominators cleared. -/
theorem krein_factors {c v w : ℤ} {p : Params}
    (F : Formulas c v w p) (hp : c*v^2 - (c-1)*w^2 = 1) :
    8*slack p.k p.θ p.τ = c^2*v*(v-1)*(4*p.f-v^2-3) ∧
    8*slack p.k p.τ p.θ = c^2*v*(v+1)*(4*p.g-v^2-3) := by
  have ht : p.t^2 = (c-1)*(c*v^2-1) := by
    rw [F.t_eq]
    linear_combination -(c-1)*hp
  have prod := product_identity F hp
  have hk := F.k_eq
  have hr := F.θ_eq
  have hs := F.τ_eq
  have hf := F.f_eq
  have hg := F.g_eq
  rw [F.order_eq] at hk
  rw [F.z_eq] at hr hs hf hg
  constructor
  · apply factor ht hk hr hs hf
    linarith only [prod, F.k_eq, F.μ_eq, hr]
  · have ht' : p.t^2 = (c-1)*(c*(-v)^2-1) := by rw [neg_sq, ht]
    have hk' : 2*p.k = c*(-v)^2-1-p.t := by rw [neg_sq, hk]
    have hr' : 2*p.τ = c*(-v)-p.t-1 := by rw [hs]; ring
    have hs' : 2*p.θ = -(c*(-v)+p.t+1) := by rw [hr]; ring
    have hg' : 2*p.g = -v*(c*(-v)+p.t)-1 := by rw [hg]; ring
    have hp' : 2*(p.k+p.τ+2*p.τ*p.θ) = c*(-v)-c := by
      linarith only [prod, F.k_eq, F.μ_eq, hs]
    rw [factor ht' hk' hr' hs' hg' hp']
    ring

/-- A lower bound on the smaller multiplicity and strict ordering of the roots. -/
theorem multiplicity_lower {c v w : ℤ} {p : Params}
    (F : Formulas c v w p) (hp : c*v^2 - (c-1)*w^2 = 1)
    (hc : 2 ≤ c) (hv : 9 ≤ v) (hw : 7 ≤ w) :
    0 < p.θ ∧ p.τ < 0 ∧ 0 < p.g ∧ p.g < p.f ∧ v^2+v-2 ≤ 4*p.g := by
  have ht : 0 < p.t := by
    rw [F.t_eq]
    have : 0 < c-1 := by omega
    positivity
  have hz : 0 < p.z := by rw [F.z_eq]; positivity
  have hzt : p.z^2-p.t^2 = p.z*v+c-1 := by
    rw [F.z_eq, F.t_eq]
    linear_combination (c-1)*hp
  have ht' : p.t < p.z := by nlinarith
  have hsmall : v < 2*(p.z-p.t) := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_right h (by omega : 0 ≤ p.z)
    have h2 := mul_le_mul_of_nonneg_left ht'.le (by omega : 0 ≤ p.z-p.t)
    linarith only [hzt, h1, h2, hc]
  have hg : v^2+v-2 ≤ 4*p.g := by
    have hi := mul_le_mul_of_nonneg_left
      (show v+1 ≤ 2*(p.z-p.t) by omega) (by omega : 0 ≤ v)
    linarith only [hi, F.g_eq]
  have hfg : p.g < p.f := by
    linarith only [F.f_eq, F.g_eq, mul_pos (by omega : 0 < v) ht]
  have hr := F.θ_eq
  have hs := F.τ_eq
  exact ⟨by omega, by omega, by nlinarith, hfg, hg⟩

theorem krein_bounds {c v w : ℤ} {p : Params}
    (F : Formulas c v w p) (hp : c*v^2 - (c-1)*w^2 = 1)
    (hc : 2 ≤ c) (hv : 9 ≤ v) (hw : 7 ≤ w) :
    0 ≤ slack p.k p.θ p.τ ∧ 0 ≤ slack p.k p.τ p.θ := by
  obtain ⟨h1,h2⟩ := krein_factors F hp
  obtain ⟨_, _, _, hfg, hg⟩ := multiplicity_lower F hp hc hv hw
  have hg' : 0 ≤ 4*p.g-v^2-3 := by omega
  have hf' : 0 ≤ 4*p.f-v^2-3 := by omega
  have hv' : 0 ≤ v-1 := by omega
  constructor
  · have : 0 ≤ c^2*v*(v-1)*(4*p.f-v^2-3) := by positivity
    omega
  · have : 0 ≤ c^2*v*(v+1)*(4*p.g-v^2-3) := by positivity
    omega

theorem absolute_bound {c v m : ℤ} (hc : 4*c-3 ≤ v) (hv : 9 ≤ v)
    (hm : v^2+v-2 ≤ 4*m) : 2*(c*v^2) ≤ m*(m+3) := by
  have ha : 0 ≤ v^2+v-2 := by nlinarith
  have hb : v^2+v+10 ≤ 4*m+12 := by omega
  have h1 := mul_le_mul hm hb (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (show 4*c ≤ v+3 by omega) (sq_nonneg v)
  have h3 : 0 ≤ v^2-6*v-15 := by nlinarith
  have h4 := mul_nonneg (sq_nonneg v) h3
  linarith only [hv, h1, h2, h4]

#print axioms krein_factors
#print axioms krein_bounds
#print axioms absolute_bound

end BookMatrix.Pell
