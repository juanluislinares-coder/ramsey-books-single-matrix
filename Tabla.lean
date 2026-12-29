import Pell

/-! # Finite illustration of Theorem 6

Run with `lean --run Tabla.lean` in the project environment. Rows are ordered
by c and then n. They describe feasible parameter sets, **not** certificates
of the existence of the corresponding graphs.

The small controls below are evaluated by Lean's kernel. The table itself
is a reproducible computation. The proof for all indices is in `Pell.lean`.
-/

open BookMatrix.Pell

example : let p := params 3 1
    p.N = 243 ∧ p.k = 110 ∧ p.lam = 37 ∧ p.μ = 60 ∧ p.a = 38 ∧ p.b = 82 := by
  decide

example : let p := params 4 1
    p.N = 676 ∧ p.k = 315 ∧ p.lam = 122 ∧ p.μ = 168 ∧ p.a = 123 ∧ p.b = 213 ∧
    p.θ = 3 ∧ p.τ = -49 ∧ p.f = 630 ∧ p.g = 45 := by
  decide

example : let p := params 2 2
    p.N = 1682 ∧ p.k = 820 ∧ p.lam = 378 ∧ p.μ = 420 ∧ p.a = 379 ∧ p.b = 461 := by
  decide

private def row (c : ℤ) (n : ℕ) : String :=
  let p := params c n
  let (v, w) := seq c n
  let xs : List ℤ := [c, n, v, w, p.N, p.k, p.lam, p.μ, p.a, p.b, p.t, p.z,
    p.θ, p.τ, p.f, p.g]
  String.intercalate "\t" (xs.map toString)

def main : IO Unit := do
  IO.println "c\tn\tv\tw\tN\tk\tlambda\tmu\ta\tb\tt\tz\ttheta\ttau\tf\tg"
  let mut count := 0
  for c in [2:201] do
    for n in [1:9] do
      if c != 2 || n != 1 then
        IO.println (row c n)
        count := count + 1
  unless count == 1591 do
    throw (IO.userError "Se esperaban 1591 filas de parámetros.")
