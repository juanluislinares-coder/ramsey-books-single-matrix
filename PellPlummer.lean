import Pell

/-! # Exact finite comparison with Plummer's Theorem 1.1

This executable checks the 713 retained pairs in 2 ≤ c ≤ 120, 1 ≤ n ≤ 6.
It is independent of the proof of Theorem 6. The source of the inequality is
D. Plummer, https://doi.org/10.5281/zenodo.25239815, Theorem 1.1.

Write l=N−1−k. For a root r of multiplicity m, the primitive idempotent
has entries m/N times 1 on the diagonal, r/k at an edge and −(1+r)/l at
a nonedge. Thus the eigenvalues of its entrywise square on the trivial,
θ and τ spaces are A/D, B/D and C/D below, where D=N² k² l². This code
requires all three eigenvalues to be positive. It stops if this or any
other hypothesis of the finite check is violated.

Put e/d=1/(D u) for u>0. Multiplying all terms in the inequality by
2d gives the three absolute values x, y, z in `testRay`, and 2d for
the kernel when the defect is positive. Use both coordinate rays, including
the limiting direction (1,0), and all three rays at which a sign changes.
On each cone between consecutive rays the weighted sum is linear and
the maximum is subadditive and positively homogeneous. Every ray in
that cone is a nonnegative combination of its two endpoints. Consequently
the five tests suffice, including the unbounded interval, without any
sampling or floating point arithmetic.
-/

namespace BookMatrix.Pell.Plummer

/-- Variables e,d are nonnegative coordinates on a test ray. -/
private def testRay (m f g δ A B C e d : ℤ) : Bool :=
  let x := |2*A*e-(m+2)*d|
  let y := |2*B*e-2*d|
  let z := |2*C*e-2*d|
  let h := if δ > 0 then 2*d else 0
  decide (m * max (max x h) (max y z) ≤ 2*δ*d + x + f*y + g*z)

/-- `none` means that this test is inapplicable and must never count as success. -/
private def rootTest (N k θ τ f g r m : ℤ) : Option Bool :=
  let l := N-1-k
  let A := m*N*k^2*l^2
  let H := fun s : ℤ => m^2*(k^2*l^2+r^2*l^2*s+(1+r)^2*k^2*(-1-s))
  let B := H θ
  let C := H τ
  let δ := m*(m+1)/2-N
  if 0 < k ∧ 0 < l ∧ 0 < f ∧ 0 < g ∧ 0 < m ∧ 1+f+g = N ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 ≤ δ ∧ A+f*B+g*C = m*A then
    let test := testRay m f g δ A B C
    some (test 0 1 && test 1 0 && test (m+2) (2*A) && test 1 B && test 1 C)
  else none

/-- Both choices of the restricted root are necessary. -/
def testParams (p : Params) : Bool :=
  let test := rootTest p.N p.k p.θ p.τ p.f p.g
  test p.θ p.f == some true && test p.τ p.g == some true

/-- Negative control, the 48-dimensional embedding in Plummer's excluded example. -/
theorem excluded_control : rootTest 1156 540 81 (-4) 48 1107 81 48 = some false := by
  decide

/-- Positive control, the parameters of the known graph of order 243. -/
theorem known_control : testParams (params 3 1) = true := by
  decide

def run : IO Unit := do
  unless rootTest 1156 540 81 (-4) 48 1107 81 48 == some false do
    throw (IO.userError "Falló el control negativo de orden 1156.")
  unless testParams (params 3 1) do
    throw (IO.userError "Falló el control positivo de orden 243.")
  let mut count := 0
  for c in [2:121] do
    for n in [1:7] do
      if c != 2 || n != 1 then
        unless testParams (params c n) do
          throw (IO.userError s!"Condición o hipótesis incumplida para c={c}, n={n}.")
        count := count+1
  unless count == 713 do
    throw (IO.userError "Se esperaban 713 pares.")
  IO.println s!"Plummer 1.1 | {count} pares | {2*count} espacios | {10*count} pruebas exactas | 0 descartes"

end BookMatrix.Pell.Plummer

def main : IO Unit := BookMatrix.Pell.Plummer.run
