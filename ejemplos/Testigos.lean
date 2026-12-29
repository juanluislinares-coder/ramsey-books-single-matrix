import Std

/-!
Check the 65 two-block witnesses. Usage: lean --run Testigos.lean DIRECTORY
The directory must contain the 65 public files a*_b*.txt.

Translations act on both blocks simultaneously. Each ordered pair has an
orbit of size m with one representative whose first vertex is 0 or m.
The direct page count uses the signs with zero diagonal. The matrix product
uses the actual diagonal of T. All operations are exact integers.

For balanced witnesses we check that the positive-deficit graph has exactly
the two original halves as components. The shifts of its edges generate all
of Z/m iff their gcd with m is one. A circulant matrix Q of order m is
invertible modulo a prime p if its first-row polynomial is coprime to X^m−1
over F_p. This certifies full rank over the integers. Transposing Q merely
reverses the shifts. The identities R=−P and L₁=L₂ also verify (27) since
all four blocks are circulants and hence commute.
-/

namespace Books65

private def requireOk (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def readField (line key : String) : IO (List Nat) := do
  let tokens := (line.trimAscii.toString.splitOn " ").filter (· != "")
  requireOk (tokens.head? == some key) s!"Se esperaba el campo {key}."
  tokens.drop 1 |>.mapM fun s => do
    let some x := s.toNat? | throw (IO.userError s!"Entero inválido en {key}.")
    return x

private def singleton (line key : String) : IO Nat := do
  let [x] ← readField line key | throw (IO.userError s!"Campo {key} inválido.")
  return x

private def mask (xs : List Nat) (m : Nat) : IO (Array Bool) := do
  let mut x := Array.replicate m false
  for i in xs do
    requireOk (i < m && !x[i]!) "Desplazamiento repetido o fuera de rango."
    x := x.set! i true
  return x

/-- Reference index in row 0 or m after translating vertex i to its block origin. -/
@[inline] private def index (m i j : Nat) : Nat :=
  (if j < m then 0 else m) + (j + 2*m - i) % m

private def signs (m : Nat) (A B : Array Bool) (block : Nat) : Array Int := Id.run do
  let mut v := Array.mkEmpty (2*m)
  for j in [0:2*m] do
    let red := if block == 0 then
      (if j < m then A[j]! else B[j-m]!)
    else
      (if j < m then B[(m-j)%m]! else !A[j-m]!)
    v := v.push (if j == block*m then 0 else if red then 1 else -1)
  return v

/-- Trim zero high coefficients before a polynomial remainder step. -/
private def trim (x : Array Nat) : Array Nat := Id.run do
  let mut t := x
  for _ in [0:x.size] do
    if t.back? != some 0 then break
    t := t.pop
  return t

/-- Fraction-free Euclidean algorithm modulo a prime. Each elimination
lowers the sum of the two degrees, so 2m+2 iterations suffice. -/
private def coprime (m p : Nat) (row : Array Int) : Bool := Id.run do
  let mut x := ((Array.replicate m 0).set! 0 (p-1)).push 1
  let mut y := Array.mkEmpty m
  for j in [0:m] do
    y := y.push (if row[m+j]! == 1 then 1 else p-1)
  for _ in [0:2*m+2] do
    if x.size == 1 || y.size == 1 then return true
    if x.isEmpty || y.isEmpty then return false
    if x.size < y.size then
      let t := y
      y := x
      x := t
    let d := x.size-y.size
    let a := x.back!
    let b := y.back!
    for i in [0:x.size] do
      let sub := if i < d then 0 else (a*y[i-d]!) % p
      x := x.set! i ((b*x[i]! + p-sub) % p)
    x := trim x
  return false

/-- Verify (26) directly on X. -/
private def cut (m : Nat) (T : Array (Array Int)) (U : Array (Array Nat))
    (ρ : Int) (X : Nat → Bool) : Bool := Id.run do
  let mut lhs := 0
  let mut rhs := 0
  for i in [0:2*m] do
    let mut z := 0
    let row := T[i/m]!
    let defRow := U[i/m]!
    for j in [0:2*m] do
      let k := index m i j
      if X j then z := z+row[k]!
      else if X i then rhs := rhs + defRow[k]!
    lhs := lhs + z*(z-ρ)
  return lhs == 4*(rhs : Int)

private def balancedChecks (m : Nat) (T : Array (Array Int)) (U : Array (Array Nat))
    (ρ : Int) : IO Nat := do
  for block in [0:2] do
    let mut g := m
    let mut inside := 0
    let mut outside := 0
    let mut weight := 0
    for j in [0:m] do
      let k := m*block+j
      let h := m*(1-block)+j
      if U[block]![k]! > 0 then g := Nat.gcd g j
      requireOk (U[block]![h]! == 0) "Déficit entre las dos mitades."
      weight := weight+U[block]![k]!
      inside := inside+T[block]![k]!
      outside := outside+T[block]![h]!
      requireOk (T[0]![j]! == -T[1]![m+j]! && U[0]![j]! == U[1]![m+j]!)
        "No coinciden los bloques correspondientes."
    requireOk (g == 1 && inside == 0 && outside == ρ && m % 2 == 1)
      "Inconsistencia en la partición de las mitades."
    requireOk (2*m-1+(T[block]![m*block]!)^2 == 1+4*(weight:Int)) "Diagonal de (25)."
  for X in [(fun i : Nat => i == 0), (fun i => i < m), (fun i => i % 2 == 0)] do
    requireOk (cut m T U ρ X) "Falló la ley del corte."
  for p in [1009, 1013, 1019, 1021] do
    if coprime m p T[0]! then return p
  throw (IO.userError "No se pudo certificar rango pleno.")

structure Result where
  a : Nat
  b : Nat
  missing : Nat
  edges : Nat
  prime : Nat
  deriving Inhabited

private def verify (path : System.FilePath) : IO Result := do
  let data ← IO.FS.readFile path
  let [aa,bb,mm,sa,sb] := (data.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
    | throw (IO.userError s!"Formato incorrecto en {path}")
  let a ← singleton aa "a"
  let b ← singleton bb "b"
  let m ← singleton mm "m"
  requireOk (path.fileName == some s!"a{a}_b{b}.txt" && a > 0 && a ≤ b &&
    b ≤ a+4 && m == a+b && m ≤ 217) s!"Parámetros incorrectos en {path}."
  let A ← mask (← readField sa "A") m
  let bs ← readField sb "B"
  let B ← mask bs m
  requireOk (!A[0]! && bs.length == a) "A contiene cero o la cardinalidad de B es incorrecta."
  for i in [0:m] do
    requireOk (A[i]! == A[(m-i)%m]!) "A no es simétrico."
  let S := #[signs m A B 0, signs m A B 1]
  let d : Int := b-a
  let y := S.map (fun row => row.foldl (· + ·) 0)
  let δ := y.map (· + d)
  let T := #[(S[0]!).set! 0 δ[0]!, (S[1]!).set! m δ[1]!]
  let N := 2*m
  let mut U := #[]
  let mut total := 0
  for block in [0:2] do
    let x := block*m
    let mut deficits := Array.mkEmpty N
    let s₁ := S[block]!
    let t₁ := T[block]!
    for j in [0:N] do
      let colour := s₁[j]!
      let s₂ := S[j/m]!
      let t₂ := T[j/m]!
      requireOk (colour == s₂[index m j x]!) "Falta simetría."
      let mut pages := 0
      let mut dot := 0
      for k in [0:N] do
        let h := index m j k
        if s₁[k]! == colour && s₂[h]! == colour then pages := pages+1
        dot := dot + t₁[k]! * t₂[h]!
      if x == j then
        requireOk (dot == (N:Int)-1+δ[block]!^2) "Diagonal incorrecta."
        deficits := deficits.push 0
      else
        let size := if colour == 1 then a else b
        requireOk (pages < size) s!"Libro prohibido en {path}, arista {x},{j}."
        let u := size-1-pages
        requireOk (dot == -4*(u:Int)) "El cuadrado y el recuento directo difieren."
        deficits := deficits.push u
        total := total+u
    U := U.push deficits
  requireOk (m*total % 2 == 0) "Suma dirigida impar."
  let missing := m*total/2
  let edges := N*(N-1)/2
  let lhs := (N:Int)*(d^2+3*((N:Int)-1))
  let rhs := (m:Int)*((3*δ[0]!-2*d)^2+(3*δ[1]!-2*d)^2)+24*(missing:Int)
  requireOk (lhs == rhs) "Falló el balance exacto."
  let ρ := 2*δ[0]!-d
  let eq := (ρ == 1 || ρ == -1) && ρ == 2*δ[1]!-d
  let p ← if eq then balancedChecks m T U ρ else pure 0
  return ⟨a,b,missing,edges,p⟩

private def ratio (x : Result) : String :=
  let g := Nat.gcd x.missing x.edges
  s!"{x.a},{x.b} = {x.missing/g}/{x.edges/g}"

def run (dir : System.FilePath) : IO Unit := do
  let entries ← dir.readDir
  let paths := (entries.filter (fun e => e.fileName.startsWith "a" && e.fileName.endsWith ".txt"))
    |>.map (·.path) |>.qsort (fun x y => x.toString < y.toString)
  requireOk (paths.size == 65) s!"Se esperaban 65 archivos, hay {paths.size}."
  let mut checked := #[]
  for path in paths do
    let x ← verify path
    checked := checked.push x
  let mut lo := checked[0]!
  let mut hi := checked[0]!
  let mut perfect := 0
  let mut balanced := 0
  for x in checked do
    if x.missing*lo.edges < lo.missing*x.edges then lo := x
    if x.missing*hi.edges > hi.missing*x.edges then hi := x
    if x.missing == 0 then perfect := perfect+1
    if x.prime > 0 then
      balanced := balanced+1
      let m := x.a+x.b
      IO.println s!"{x.a},{x.b} | piezas {m}+{m} | rango {m} módulo {x.prime} | 3 cortes"
  IO.println s!"Casos {checked.size} | perfectas {perfect} | equilibradas {balanced}"
  IO.println s!"Déficit medio mínimo {ratio lo} | máximo {ratio hi}"

end Books65

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Uso: lean --run Testigos.lean DIRECTORIO")
  Books65.run dir
