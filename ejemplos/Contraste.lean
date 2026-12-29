import Std

/-!
Recuento independiente de las filas 4, 5 y 6 de la tabla 2.
Usa la recurrencia de segundo orden, en vez de la transformación de Tabla.
Para el grafo de Delsarte genera las palabras ternarias y cuenta las páginas
directamente por intersección de vecindades. Sólo requiere Std.
-/

private def requireCheck (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def parameters (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  requireCheck (lines.size == 1592) "Se esperaban la cabecera y 1591 filas"
  requireCheck (lines[0]! == "c\tn\tv\tw\tN\tk\tlambda\tmu\ta\tb\tt\tz\ttheta\ttau\tf\tg") "Cabecera inválida"
  let mut idx := 1
  for cc in [2:201] do
    let c : Int := cc
    let mut v0 : Int := 1
    let mut w0 : Int := 1
    let mut v := 4*c-3
    let mut w := 4*c-1
    for nn in [1:9] do
      if cc != 2 || nn != 1 then
        let tag := s!"c={cc}, n={nn}"
        let some [ci, ni, vi, wi, N, k, l, m, a, b, t, z, r, s, f, g] :=
          (lines[idx]!.splitOn "\t").mapM String.toInt?
          | throw (IO.userError tag)
        requireCheck (ci == c && ni == (nn : Int) && v == vi && w == wi &&
          c*v^2-(c-1)*w^2 == 1 && N == c*v^2 && z == c*v && t == (c-1)*w) tag
        requireCheck (2*k == N-1-t && 4*m == N-c && l == m-t-1 && a == l+1 &&
          b == m+t && N-2*(a+b) == c && 0 < a && a ≤ b && 0 < m && m < k &&
          k < N-1 && k*(k-l-1) == (N-1-k)*m) tag
        requireCheck (2*r == z-t-1 && 2*s == -z-t-1 && r+s == l-m && r*s == m-k &&
          2*f == v*(z+t)-1 && 2*g == v*(z-t)-1 && f+g == N-1 &&
          0 < g && g < f && k+f*r+g*s == 0) tag
        let lhs := (k+r)*(s+1)^2-(r+1)*(k+r+2*r*s)
        let rhs := (k+s)*(r+1)^2-(s+1)*(k+s+2*r*s)
        requireCheck (8*lhs == c^2*v*(v-1)*(4*f-v^2-3) &&
          8*rhs == c^2*v*(v+1)*(4*g-v^2-3) && 0 ≤ lhs && 0 ≤ rhs &&
          2*N ≤ f*(f+3) && 2*N ≤ g*(g+3)) tag
        idx := idx+1
      let vn := (4*c-2)*v-v0
      let wn := (4*c-2)*w-w0
      v0 := v
      w0 := w
      v := vn
      w := wn
  requireCheck (idx == lines.size) "Faltan filas"
  IO.println "1591 filas | parámetros, Krein (19) y cota absoluta correctos"

-- Coeficientes de (X−1)(X⁵+X⁴+2X³+X²+2) sobre F₃ y sus primeras cinco traslaciones.
private def word (i : Nat) : Array Nat := Id.run do
  let h : Array Nat := #[1,2,2,2,1,0,1,0,0,0,0]
  let mut x := #[]
  for j in [0:11] do
    let mut z := 0
    for k in [0:5] do z := z + ((i / (3^k)) % 3) * h[(j+11-k)%11]!
    x := x.push (z % 3)
  return x

private def distance (x y : Array Nat) : Nat := Id.run do
  let mut d := 0
  for i in [0:11] do
    if x[i]! != y[i]! then d := d+1
  return d

private def delsarte : IO Unit := do
  let words := (Array.range 243).map word
  let mut adj : Array (Array Bool) := #[]
  for x in words do
    let row := words.map fun y => distance x y == 9
    requireCheck (row.count true == 110 && words.count x == 1) "Grado o palabra incorrectos"
    adj := adj.push row
  let mut red := 0
  let mut blue := 0
  for i in [0:243] do
    let xi := adj[i]!
    for j in [0:i] do
      let xj := adj[j]!
      let col := xi[j]!
      let mut pages := 0
      for k in [0:243] do
        if k != i && k != j && xi[k]! == col && xj[k]! == col then pages := pages+1
      requireCheck (pages == if col then 37 else 81) s!"Arista {i},{j} con {pages} páginas"
      if col then red := red+1 else blue := blue+1
  requireCheck (red == 13365 && blue == 16038) "Número de aristas incorrecto"
  IO.println s!"Delsarte | {red} rojas de 37 páginas | {blue} azules de 81 páginas | {red+blue} aristas"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Uso: lean --run Contraste.lean parametros.tsv")
  parameters path
  delsarte
