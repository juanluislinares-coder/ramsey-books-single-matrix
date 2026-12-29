# Una matriz para los números de Ramsey de libros

**Juan Luis Linares Oyarzún** · [ORCID 0009-0007-6510-8409](https://orcid.org/0009-0007-6510-8409) · versión 1.2.0 · 29 de diciembre de 2026

[Zenodo · 10.5281/zenodo.25761864](https://doi.org/10.5281/zenodo.25761864) · [Repositorio / Repository](https://github.com/juanluislinares-coder/ramsey-books-single-matrix)

[Artículo en español](Articulo.pdf) · [English article](Article.pdf) · [TeX en español](Articulo.tex) · [English TeX](Article.tex) · [Índice de pruebas](Indice.lean) · [Controles y datos](CONTROLES.md)

La matriz simétrica T permite leer en cada entrada fuera de la diagonal de su cuadrado cuántas páginas faltan para alcanzar el máximo permitido en una arista. Usamos esa identidad para estudiar las coloraciones que evitan dos libros de tamaños prescritos.

| Resultado | Qué se obtiene | Límite |
|---|---|---|
| **6** | Para cada exceso entero c ≥ 2, infinitos juegos de parámetros que cumplen integralidad, ambas condiciones de Krein y la cota absoluta. | La existencia de grafos con esos parámetros se estudia aparte. |
| **7** | Tres cotas explícitas, con constantes 6, 14 y 7, para grados ajustados, norma y discrepancia de cortes. | Se obtiene el orden de las dos últimas. Las mejores constantes y el orden óptimo de la primera para holgura pequeña siguen abiertos. |
| **9** | En una coloración equilibrada que evita ambos libros, el grafo de déficit positivo es conexo, tiene componentes todas pares o consta de dos mitades impares. | La hipótesis de evitación es esencial en la prueba. |
| **10** | En el tercer caso del 9, los bloques diagonales tienen espectros opuestos y los laplacianos son coespectrales si al bloque cruzado le faltan a lo más dos unidades de rango. En ese caso b = a + 1. | La extensión a tres o más unidades se deja abierta. |

El teorema 11 añade dos identidades para los ciclos de cuatro cuando N = 2(a+b) y la diagonal ajustada se anula. Si se evitan ambos libros, invertir una sola arista no reduce la cantidad de ciclos de cuatro con un número par de aristas azules.

## Cambios de la versión 1.2.0 · Changes in version 1.2.0

- Se corrige el problema abierto 4. La versión 1.1.0 daba 1,06 y 0,33 como cocientes mayores de la norma y de los cortes. Esas cifras valen para las 267 coloraciones al azar. En las 65 de la obra citada llegan a 1,68 y 0,55. `ejemplos/cocientes.py` repite las medidas.
- S1N se describe como inteligencia artificial de optimización creada por el autor y se nombra en el resumen. El teorema 11 se anuncia en el resumen y en la introducción y tiene su fila en la tabla 2. Cada fórmula numerada lleva su fuente.
- No cambia ningún enunciado, demostración ni módulo de Lean.

Open Problem 4 is corrected. Version 1.1.0 gave 1.06 and 0.33 as the largest norm and cut quotients. Those values hold for the 267 random colorings. In the 65 colorings of the cited work they reach 1.68 and 0.55. S1N is described as an artificial intelligence system for optimization created by the author. Theorem 11 is announced in the abstract and introduction, and every numbered formula states its source. No statement, proof or Lean module has changed.

## Comprobación de los once enunciados

Se necesitan Git, Bash y Lean 4.29.1 con Lake y leanchecker. Con elan, la versión se elige mediante `lean-toolchain`. Mathlib queda fijada en `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Desde la raíz del proyecto, con acceso a las dependencias, ejecute

```sh
lake exe cache get
bash verificar.sh
```

Si ya tiene un proyecto con las dependencias compiladas en las revisiones de `lake-manifest.json`, puede reutilizarlas directamente. Sustituya la ruta en esta orden por la raíz de ese proyecto.

```sh
MATHLIB_PROYECTO=/ruta/al/proyecto bash verificar.sh
```

El guion compila 37 módulos, incluidos dos programas de comprobación finita, en un directorio nuevo dentro de `build/`. Imprime su ruta al principio. Revisa los 37 con `leanchecker`, muestra los avisos y comprueba que las 39 consultas de `Indice.lean` sólo usen los axiomas usuales de Lean. Cada módulo deja archivos `.log` y `.check`. La última etapa genera `parametros.tsv` en esa misma carpeta, lo contrasta con el listado distribuido cuando está presente y ejecuta la prueba finita de Plummer. La opción `MATRIZ_TAREAS=3 bash verificar.sh` separa tres ramas de compilación. El modo predeterminado es secuencial.

| Teorema | Declaraciones centrales del espacio de nombres `BookMatrix` |
|---|---|
| 1 | `gram`, `criterion` |
| 2 | `perfect_iff` |
| 3 | `classification`, `srg_above` |
| 4 | `excess`, `excess_equality` |
| 5 | `bounded_iff` |
| **6** | `Pell.theorem6`, `Pell.infinitely_many`, `Pell.koval` |
| **7** | `degrees_sharp`, `order_sharp`, `discrepancy_sharp`, `Affine.unbounded_orders`, `Affine.OrderWitness.real_bounds` |
| 8 | `energy_all`, `lap_square`, `count_by_multiplicity` |
| **9** | `sees_union`, `trichotomy`, `halves_need_even` |
| **10** | `mirror_two`, `theorem10`, `theorem10_components` |
| 11 | `Level.missing`, `four_cycle_law`, `cube_law`, `even_le_odd`, `flip_swaps`, `well`, `cube_sign`, `Balanced.toLevel` |

Las declaraciones precisas, incluidos sus supuestos, están en los archivos Lean. Las referencias literarias, la procedencia de los ejemplos, las cifras de los ensayos y la prioridad bibliográfica quedan fuera de la certificación del núcleo.

## Parámetros, grafo de Delsarte, testigos y PDF

El [archivo completo de Zenodo](https://zenodo.org/records/25761864/files/Matriz_unica_v1.2.0.zip?download=1) incluye los dos PDF, el listado de parámetros y los 65 testigos. En el árbol de fuentes se conservan sus programas y las huellas de los datos. Para repetir el conteo desde las fuentes, copie los 65 archivos de [la edición original](https://doi.org/10.5281/zenodo.25735839) en `ejemplos/witnesses/`, respetando los nombres de `ejemplos/Testigos.sha256`. Desde la raíz del archivo completo, compruebe las huellas antes de generar archivos adicionales.

```sh
shasum -a 256 -c SHA256SUMS.txt
cd ejemplos
lean -j1 --run Contraste.lean ../parametros.tsv
shasum -a 256 -c Testigos.sha256
lean -j1 --run Testigos.lean witnesses
python3 cocientes.py witnesses
python3 ciclos.py
cd ..
```

Los dos programas en Lean de esta carpeta sólo requieren Lean y Std. `cocientes.py` mide los tres cocientes del problema abierto 4 y necesita Python con NumPy. `ciclos.py` cuenta uno a uno los ciclos de cuatro del teorema 11 y sólo necesita Python. Desde el árbol de fuentes, use para Contraste la ruta al listado que genera el guion de verificación. Para componer ambos artículos con pdfLaTeX, incluidos los dibujos vectoriales y los enlaces internos, ejecute dos pasadas por idioma. Se necesitan los paquetes de TeX de los preámbulos, entre ellos TikZ, Latin Modern y Babel en español e inglés.

```sh
for fuente in Articulo Article
do
  pdflatex -halt-on-error "$fuente.tex"
  pdflatex -halt-on-error "$fuente.tex"
done
```

## English guide

**A single matrix for book Ramsey numbers.** Read `Article.pdf` or compile [Article.tex](Article.tex) twice. The four highlighted results concern feasible parameter sets for every excess, quantitative bounds, connected components and spectral symmetry. Theorem 11 also gives exact identities for four-cycles when N = 2(a+b) and the adjusted diagonal vanishes. Feasible parameters alone do not certify graphs. See Section 10 for the scope of the formalization and the distinction between proofs and experiments.

Use Lean 4.29.1 and the pinned Lake manifest. Run `lake exe cache get` followed by `bash verificar.sh`, or set `MATHLIB_PROYECTO` to a project with the exact dependencies already built. The script checks 37 modules with Lean and leanchecker, audits the declarations indexed above, regenerates 1,591 parameter rows and runs 7,130 finite tests. The two additional Lean programs in ejemplos require only Lean and Std. `cocientes.py` (Python with NumPy) measures the quotients in Open Problem 4, and `ciclos.py` (Python) counts the four-cycles of Theorem 11 one by one. Contraste independently checks the parameter table and counts all 29,403 edges of the Delsarte example. Use the commands above in the [full archive](https://zenodo.org/records/25761864/files/Matriz_unica_v1.2.0.zip?download=1) to check all hashes and recount the 65 public colorings. Historical samples in Table 2 are documented in [CONTROLES.md](CONTROLES.md). The archive excludes private searches.

## Licencias · Licenses

© 2026 Juan Luis Linares Oyarzún. Los dos artículos, sus fuentes TeX, la documentación y la tabla se distribuyen bajo [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Las pruebas Lean, los programas y la configuración del proyecto se distribuyen bajo [Apache-2.0](LICENSE-Apache-2.0.txt). Los testigos públicos conservan la licencia y la atribución indicadas a continuación.

The articles, TeX sources, documentation and parameter table are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs, programs and project configuration are licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). The original witnesses retain their CC BY 4.0 license and attribution below.

## Procedencia y atribución

Juan Luis Linares Oyarzún dirigió la investigación y creó S1N. La declaración al final de cada artículo detalla las contribuciones de Claude y las herramientas de OpenAI a la investigación, revisión y formalización. Los 65 archivos de `ejemplos/witnesses/` se reproducen sin cambios de J. L. Linares O., *Un criterio unificado para números de Ramsey de libros y 36 valores nuevos* (2026), [Zenodo](https://doi.org/10.5281/zenodo.25735839), [repositorio](https://github.com/juanluislinares-coder/ramsey-books-unified-criterion), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Ese DOI identifica la obra anterior.
