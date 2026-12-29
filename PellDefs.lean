import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Finite.Basic

/-! # The parameters in Theorem 6

All quantities except the sequence index are integers. The field equations in
`Valid` certify exact division in each of the formulae in `params`. The spectral
conditions refer to feasible parameters only, without assuming a graph exists.
-/

namespace BookMatrix.Pell

def step (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((2*c-1)*p.1 + 2*(c-1)*p.2, 2*c*p.1 + (2*c-1)*p.2)

def seq (c : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n+1 => step c (seq c n)

structure Params where
  N : ℤ
  k : ℤ
  μ : ℤ
  lam : ℤ
  t : ℤ
  a : ℤ
  b : ℤ
  z : ℤ
  θ : ℤ
  τ : ℤ
  f : ℤ
  g : ℤ

def params (c : ℤ) (n : ℕ) : Params :=
  let v := (seq c n).1
  let w := (seq c n).2
  let N := c*v^2
  let t := (c-1)*w
  let μ := (N-c)/4
  let z := c*v
  ⟨N, (N-1-t)/2, μ, μ-t-1, t, μ-t, μ+t, z,
   (z-t-1)/2, -(z+t+1)/2, (v*(z+t)-1)/2, (v*(z-t)-1)/2⟩

def slack (k r s : ℤ) : ℤ := (k+r)*(s+1)^2 - (r+1)*(k+r+2*r*s)

structure Valid (c : ℤ) (p : Params) : Prop where
  k_eq : 2*p.k = p.N-1-p.t
  μ_eq : 4*p.μ = p.N-c
  a_eq : p.a = p.μ-p.t
  b_eq : p.b = p.μ+p.t
  lam_eq : p.lam = p.a-1
  a_pos : 1 ≤ p.a
  ab : p.a ≤ p.b
  k_pos : 0 < p.k
  k_lt : p.k < p.N-1
  row : p.N-1+p.t^2 = c*(p.N-1)
  gap : p.b-p.a = 2*p.t
  excess : p.N-2*(p.a+p.b) = c
  lam_ge : 0 ≤ p.lam
  μ_pos : 0 < p.μ
  μ_lt : p.μ < p.k
  b_eq_graph : p.b = p.N-1-2*p.k+p.μ
  feasible : p.k*(p.k-p.lam-1) = (p.N-p.k-1)*p.μ
  θ_eq : 2*p.θ = p.z-p.t-1
  τ_eq : 2*p.τ = -(p.z+p.t+1)
  signs : 0 < p.θ ∧ p.τ < 0
  roots_sum : p.θ+p.τ = p.lam-p.μ
  roots_mul : p.θ*p.τ = p.μ-p.k
  multiplicities : 0 < p.g ∧ p.g < p.f ∧ p.f+p.g = p.N-1
  trace_eq : p.k+p.f*p.θ+p.g*p.τ = 0
  krein₁ : (p.θ+1)*(p.k+p.θ+2*p.θ*p.τ) ≤ (p.k+p.θ)*(p.τ+1)^2
  krein₂ : (p.τ+1)*(p.k+p.τ+2*p.τ*p.θ) ≤ (p.k+p.τ)*(p.θ+1)^2
  absolute_f : 2*p.N ≤ p.f*(p.f+3)
  absolute_g : 2*p.N ≤ p.g*(p.g+3)

end BookMatrix.Pell
