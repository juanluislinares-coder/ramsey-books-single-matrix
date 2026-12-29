import PellDefs

/-! # Recurrence, Pell equation and integer witnesses for all divisions -/

namespace BookMatrix.Pell
set_option maxHeartbeats 800000

theorem initial (c : ℤ) :
    seq c 0 = (1, 1) ∧ seq c 1 = (4*c-3, 4*c-1) := by
  refine ⟨rfl, ?_⟩
  simp only [seq, step, Prod.mk.injEq]
  constructor <;> ring

theorem recurrence (c : ℤ) (n : ℕ) :
    (seq c (n+2)).1 = (4*c-2)*(seq c (n+1)).1 - (seq c n).1 ∧
    (seq c (n+2)).2 = (4*c-2)*(seq c (n+1)).2 - (seq c n).2 := by
  simp only [seq, step]
  constructor <;> ring

theorem pell_eq (c : ℤ) (n : ℕ) :
    c*(seq c n).1^2 - (c-1)*(seq c n).2^2 = 1 := by
  induction n with
  | zero => simp only [seq]; ring
  | succ n ih =>
    simp only [seq, step]
    linear_combination ih

theorem both_odd (c : ℤ) (n : ℕ) :
    ∃ i j : ℤ, (seq c n).1 = 2*i+1 ∧ (seq c n).2 = 2*j+1 := by
  induction n with
  | zero => exact ⟨0, 0, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i, j, hi, hj⟩ := ih
    refine ⟨c*(seq c n).1 + (c-1)*(seq c n).2-i-1,
      c*((seq c n).1+(seq c n).2)-j-1, ?_, ?_⟩
    · simp only [seq, step]; linear_combination -hi
    · simp only [seq, step]; linear_combination -hj

theorem growth {c : ℤ} (hc : 2 ≤ c) (n : ℕ) :
    1 ≤ (seq c n).1 ∧ 1 ≤ (seq c n).2 ∧
    (seq c n).1+4 ≤ (seq c (n+1)).1 ∧
    (seq c n).2+6 ≤ (seq c (n+1)).2 := by
  have pos : 1 ≤ (seq c n).1 ∧ 1 ≤ (seq c n).2 := by
    induction n with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      obtain ⟨hv, hw⟩ := ih
      simp only [seq, step]
      constructor <;> nlinarith
  obtain ⟨hv, hw⟩ := pos
  refine ⟨hv, hw, ?_, ?_⟩ <;> simp only [seq, step] <;> nlinarith

theorem bounds {c : ℤ} {n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (h : c ≠ 2 ∨ n ≠ 1) :
    9 ≤ (seq c n).1 ∧ 4*c-3 ≤ (seq c n).1 ∧ 7 ≤ (seq c n).2 := by
  have high : ∀ i : ℕ, 4*c-3+4*(i:ℤ) ≤ (seq c (i+1)).1 ∧
      4*c-1 ≤ (seq c (i+1)).2 := by
    intro i
    induction i with
    | zero => rw [(initial c).2]; simp
    | succ i ih =>
      obtain ⟨_, _, hu, hw⟩ := growth hc (i+1)
      omega
  cases n with
  | zero => omega
  | succ i =>
    obtain ⟨hu, hw⟩ := high i
    omega

/-- The order grows strictly. Any tail of the sequence has distinct orders. -/
theorem order_strict {c : ℤ} (hc : 2 ≤ c) :
    StrictMono (fun n => (params c n).N) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have ⟨hv, _, h, _⟩ := growth hc i
  change c*(seq c i).1^2 < c*(seq c (i+1)).1^2
  apply mul_lt_mul_of_pos_left _ (by omega : 0 < c)
  nlinarith

structure Formulas (c v w : ℤ) (p : Params) : Prop where
  order_eq : p.N = c*v^2
  t_eq : p.t = (c-1)*w
  z_eq : p.z = c*v
  k_eq : 2*p.k = p.N-1-p.t
  μ_eq : 4*p.μ = p.N-c
  a_eq : p.a = p.μ-p.t
  b_eq : p.b = p.μ+p.t
  lam_eq : p.lam = p.a-1
  θ_eq : 2*p.θ = p.z-p.t-1
  τ_eq : 2*p.τ = -(p.z+p.t+1)
  f_eq : 2*p.f = v*(p.z+p.t)-1
  g_eq : 2*p.g = v*(p.z-p.t)-1

theorem formulas (c : ℤ) (n : ℕ) :
    Formulas c (seq c n).1 (seq c n).2 (params c n) := by
  obtain ⟨i,j,hi,hj⟩ := both_odd c n
  have hN : c*(seq c n).1^2 - c = 4*(c*i*(i+1)) := by rw [hi]; ring
  have hw : (c-1)*(seq c n).2 = 2*((c-1)*j)+c-1 := by rw [hj]; ring
  have hv : c*(seq c n).1 = 2*(c*i)+c := by rw [hi]; ring
  have hu : c*(seq c n).1+(c-1)*(seq c n).2 = 2*(c*i+(c-1)*j+c-1)+1 := by omega
  have hd : c*(seq c n).1-(c-1)*(seq c n).2 = 2*(c*i-(c-1)*j)+1 := by omega
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [params]; omega
  · dsimp only [params]; omega
  · dsimp only [params]; omega
  · dsimp only [params]; omega
  · dsimp only [params]
    generalize eq : c*i+(c-1)*j+c-1 = u at hu
    have hh : (seq c n).1*(c*(seq c n).1+(c-1)*(seq c n).2)-1 = 2*(2*i*u+i+u) := by
      rw [hu, hi]
      ring
    omega
  · dsimp only [params]
    generalize eq : c*i-(c-1)*j = u at hd
    have hh : (seq c n).1*(c*(seq c n).1-(c-1)*(seq c n).2)-1 = 2*(2*i*u+i+u) := by
      rw [hd, hi]
      ring
    omega

#print axioms recurrence
#print axioms pell_eq
#print axioms both_odd
#print axioms order_strict
#print axioms formulas

end BookMatrix.Pell
