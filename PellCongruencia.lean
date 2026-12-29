import Pell
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-! # The parity test of Kovaľ, Corollary 4.1

For either restricted root the level is N. Whenever the level is odd the
conclusion holds, even without the extra premise on ν. This check concerns
Corollary 4.1 alone. It makes no assertion about Theorem 3.1 of that paper.
-/

namespace BookMatrix.Pell
set_option maxHeartbeats 1000000

/-- The level for the ordered pair of restricted roots ρ, η. -/
def level (p : Params) (ρ η : ℤ) : ℤ :=
  p.N / (Int.gcd p.N (p.k-ρ) : ℤ) * |η-ρ|

/-- The parity test when the level is odd. The argument m is a multiplicity. -/
def parityTest (ℓ m : ℤ) : Prop :=
  ℓ % 2 = 1 →
    2 ∣ m ∧
    (∃ Δ : ℤ, 0 < Δ ∧ (-1 : ℤ)^(m.toNat/2) ≡ Δ [ZMOD 4] ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Δ → (q : ℤ) ∣ ℓ) ∧
    ((∀ q : ℕ, q.Prime → (q : ℤ) ∣ ℓ → q % 4 = 1) → 4 ∣ m)

private theorem gcd_lemma {N k z i : ℤ} (hz : 0 < z)
    (hN : N = z*(2*i+1)) (hk : 2*k = N-z ∨ 2*k = N+z) :
    (Int.gcd N k : ℤ) = z := by
  have h1 : z ∣ N := ⟨2*i+1, hN⟩
  have h2 : z ∣ k := by
    rcases hk with h|h
    · exact ⟨i, by linarith⟩
    · exact ⟨i+1, by linarith⟩
  apply Int.dvd_antisymm (by omega) hz.le
  · have hn := Int.gcd_dvd_left N k
    have hd := dvd_mul_of_dvd_right (Int.gcd_dvd_right N k) 2
    rcases hk with h|h
    · rw [show z = N-2*k by omega]
      exact Int.dvd_sub hn hd
    · rw [show z = 2*k-N by omega]
      exact Int.dvd_sub hd hn
  · rw [Int.gcd_eq_gcd_ab]
    exact Int.dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem both_levels {c : ℤ} {n : ℕ} (hc : 2 ≤ c) :
    let p := params c n
    level p p.θ p.τ = p.N ∧ level p p.τ p.θ = p.N := by
  let p := params c n
  let v := (seq c n).1
  have F : Formulas c v (seq c n).2 p := formulas c n
  obtain ⟨i, _, hi, _⟩ := both_odd c n
  change v = 2*i+1 at hi
  have hv : 1 ≤ v := (growth hc n).1
  have hz : 0 < p.z := by rw [F.z_eq]; positivity
  have hN : p.N = p.z*v := by rw [F.order_eq, F.z_eq]; ring
  have he := hN.trans (congrArg (p.z * ·) hi)
  have hθ := F.θ_eq
  have hτ := F.τ_eq
  have hk := F.k_eq
  have h1 : (Int.gcd p.N (p.k-p.θ) : ℤ) = p.z :=
    gcd_lemma hz he (Or.inl (by omega))
  have h2 : (Int.gcd p.N (p.k-p.τ) : ℤ) = p.z :=
    gcd_lemma hz he (Or.inr (by omega))
  have h3 : p.N/p.z*p.z = p.N := Int.ediv_mul_cancel ⟨v, hN⟩
  change level p p.θ p.τ = p.N ∧ level p p.τ p.θ = p.N
  unfold level
  rw [h1, h2, show p.τ-p.θ = -p.z by omega, show p.θ-p.τ = p.z by omega,
    abs_neg, abs_of_pos hz, h3]
  exact ⟨rfl,rfl⟩

private theorem primes_one (n : ℕ) (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hq := h p hp hd
    obtain ⟨k,hk⟩ := hd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk hn; omega
    have hklt : k < n := by
      have hpk := mul_le_mul_of_nonneg_right hp.two_le (Nat.zero_le k)
      omega
    have hk4 := ih k hklt hk0 (fun q hq hqk => h q hq
      (dvd_trans hqk (show k ∣ n from ⟨p, by rw [hk, mul_comm]⟩)))
    rw [hk, Nat.mul_mod, hq, hk4]

private theorem parity_aux {N m : ℤ} (hn : 0 < N)
    (h2 : N%2 = 1 → 2 ∣ m) (h4 : N%4 = 1 → 4 ∣ m) :
    parityTest N m := by
  intro ho
  refine ⟨h2 ho, ⟨N^(m.toNat/2), by positivity, ?_, ?_⟩, ?_⟩
  · by_cases h : N%4 = 1
    · have h' := h4 h
      have he : m.toNat/2 = 2*(m.toNat/4) := by omega
      have hN : (-1:ℤ)^2 ≡ N^2 [ZMOD 4] := by
        have he' : (1 : ℤ) ≡ N [ZMOD 4] := by unfold Int.ModEq; omega
        rw [show (-1 : ℤ)^2 = 1^2 by norm_num]
        exact he'.pow 2
      rw [he, pow_mul, pow_mul]
      exact hN.pow _
    · exact Int.ModEq.pow _ (show (-1:ℤ) ≡ N [ZMOD 4] by unfold Int.ModEq; omega)
  · intro q hq hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hq.dvd_of_dvd_pow hd
  · intro hh
    have he : N.toNat % 4 = 1 := by
      apply primes_one N.toNat (by omega)
      intro q hq hd
      have hh' := Int.natCast_dvd_natCast.mpr hd
      rw [Int.toNat_of_nonneg hn.le] at hh'
      exact hh q hq hh'
    exact h4 (by omega)

theorem koval {c : ℤ} {n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (h : c ≠ 2 ∨ n ≠ 1) :
    let p := params c n
    parityTest (level p p.θ p.τ) p.g ∧ parityTest (level p p.τ p.θ) p.f := by
  let p := params c n
  let v := (seq c n).1
  let w := (seq c n).2
  have F : Formulas c v w p := formulas c n
  have V : Valid c p := family hc hn h
  have hp : c*v^2-(c-1)*w^2 = 1 := pell_eq c n
  have hN : 0 < p.N := by linarith only [V.k_lt, V.k_pos]
  have hi : ∃ i j : ℤ, v = 2*i+1 ∧ w = 2*j+1 := both_odd c n
  obtain ⟨i,j,hi,hj⟩ := hi
  have he : p.N-c = 4*(c*i*(i+1)) := by rw [F.order_eq, hi]; ring
  have h1 : 2*p.f = (c-1)*w*(w+v) := by
    rw [F.f_eq, F.z_eq, F.t_eq]; linear_combination hp
  have h2 : 2*p.g = (c-1)*w*(w-v) := by
    rw [F.g_eq, F.z_eq, F.t_eq]; linear_combination hp
  have hf : c-1 ∣ p.f := by
    refine ⟨w*(j+i+1), ?_⟩
    rw [show w+v = 2*(j+i+1) by omega] at h1
    linarith only [h1]
  have hg : c-1 ∣ p.g := by
    refine ⟨w*(j-i), ?_⟩
    rw [show w-v = 2*(j-i) by omega] at h2
    linarith only [h2]
  have h3 : ∀ m : ℤ, c-1 ∣ m → parityTest p.N m := by
    intro m hd
    apply parity_aux hN
    · intro h'
      exact dvd_trans (show 2 ∣ c-1 by omega) hd
    · intro h'
      exact dvd_trans (show 4 ∣ c-1 by omega) hd
  obtain ⟨hθ,hτ⟩ := both_levels (n := n) hc
  change parityTest (level p p.θ p.τ) p.g ∧ parityTest (level p p.τ p.θ) p.f
  rw [hθ, hτ]
  exact ⟨h3 _ hg, h3 _ hf⟩

#print axioms both_levels
#print axioms koval

end BookMatrix.Pell
