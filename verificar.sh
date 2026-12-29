#!/usr/bin/env bash
# Verificación independiente del manuscrito. No instala ni modifica dependencias.
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
root=${MATHLIB_PROYECTO:-"$base"}
export LEAN_NUM_THREADS=1
export LEAN_SYSROOT="$(lean --print-prefix)"
export PATH="$LEAN_SYSROOT/bin:$PATH"
lean --version | grep 'version 4.29.1,'
expected=5e932f97dd25535344f80f9dd8da3aab83df0fe6
if [[ "$(git -C "$root/.lake/packages/mathlib" rev-parse HEAD)" != "$expected" ]]; then
  echo "Se necesita Mathlib $expected. Consulte README.md." >&2
  exit 2
fi
mkdir -p build
work=$(mktemp -d "$base/build/revision.XXXXXXXX")
echo "$work"
export LEAN_PATH="$work"
for path in "$root"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$path" ]] && export LEAN_PATH="$LEAN_PATH:$path"
done
cp ./*.lean modulos.txt "$work"/
cd "$work"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom)([^[:alnum:]_]|$)' *.lean; then
  echo "Revisar las declaraciones señaladas antes de compilar." >&2
  exit 3
fi
check_lean_module() {
  local m="$1"
  [[ "$m" =~ ^[A-Za-z0-9_]+$ ]] || exit 4
  [[ -f "$m.lean" && ! -f "$m.olean" ]] || exit 5
  nice -n 10 lean -j1 -M4800 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 6; }
  if grep -E 'sorryAx|error:|Lean.ofReduceBool|Lean.trustCompiler' "$m.log"; then exit 7; fi
  if grep 'depends on axioms' "$m.log" | grep -vE '\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 8; fi
  grep -F 'warning:' "$m.log" || true
  nice -n 10 leanchecker -v "$m" > "$m.check" 2>&1 || { cat "$m.check"; exit 9; }
  grep -Fxq "replaying $m" "$m.check"
  echo "$m OK"
}
check_group() {
  local m
  for m in "$@"; do check_lean_module "$m"; done
}
if [[ ${MATRIZ_TAREAS:-1} == 3 ]]; then
  check_lean_module MatrizUnica3
  check_group Clasificacion ClasificacionTeoremas PellDefs PellRec PellFilters Pell PellCongruencia MatrizPell Familia Tabla PellPlummer &
  p1=$!
  check_group OrdenGeneral OrdenAfinado Extremos ExtremosBipartito Plano PlanoDoble PlanoOrden PlanoCuerpo PlanoExtremo &
  p2=$!
  check_group Piezas Resortes Espejo Componentes Ciclos SimetriaBase SimetriaDos SimetriaPuente SimetriaTrazas Simetria MultiplicidadEspacios
  wait "$p1"; wait "$p2"
  check_group Bloques Mitades EspejoComponentes Multiplicidad Indice
else
  while read -r m; do check_lean_module "$m"; done < modulos.txt
fi
modules=0
while read -r m; do
  test -s "$m.olean"
  grep -Fxq "replaying $m" "$m.check"
  modules=$((modules+1))
done < modulos.txt
test "$modules" -eq "$(ls -1 *.lean | wc -l)"
test "$(grep -c 'depends on axioms' Indice.log)" -eq "$(grep -c '^#print axioms ' Indice.lean)"
printf '%s módulos comprobados por Lean y leanchecker.\n' "$modules"
nice -n 10 lean -j1 --run Tabla.lean > parametros.tsv
test "$(wc -l < parametros.tsv)" -eq 1592
if [[ -f "$base/parametros.tsv" ]]; then cmp "$base/parametros.tsv" parametros.tsv; fi
nice -n 10 lean -j1 --run PellPlummer.lean
echo 'Tabla de parámetros reproducida. Los ensayos numéricos se distinguen de las pruebas del núcleo.'
