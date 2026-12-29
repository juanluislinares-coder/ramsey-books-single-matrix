# Controles del artículo

Las pruebas de los once teoremas se consultan en [Indice.lean](Indice.lean). Los experimentos de la tabla 2 tienen unidades distintas y en ocasiones se superponen. Las cifras que siguen corresponden a la edición del 29 de diciembre de 2026.

## Qué se puede repetir con la entrega

- `Tabla.lean` genera 1.591 filas, con una cabecera adicional. Usa la transformación de dos coordenadas. `ejemplos/Contraste.lean` lee el listado y calcula ambas sucesiones por recurrencias de segundo orden. Comprueba el orden de las filas, los 16 campos, las dos factorizaciones (19), las desigualdades de Krein y la cota absoluta con enteros. En la tabla, `theta, tau` designan las raíces restringidas y `f, g` sus multiplicidades respectivas.
- El mismo programa construye el grafo de Delsarte de orden 243. Elige las 243 combinaciones ternarias de cinco desplazamientos del polinomio (X−1)(X⁵+X⁴+2X³+X²+2) en longitud 11. Colorea de rojo las parejas a distancia 9. Cada vértice tiene grado rojo 110. Hay 13.365 aristas rojas con 37 páginas y 16.038 azules con 81. Se obtiene (a,b,c) = (38,82,3).
- `PellPlummer.lean` examina 2 ≤ c ≤ 120, 1 ≤ n ≤ 6, salvo (2,1). En cada uno de los 713 pares prueba cinco direcciones en cada uno de los dos espacios propios. Ninguna de las 7.130 pruebas elimina parámetros. Los controles de referencia rechazan el ejemplo de orden 1.156 y aceptan el de 243. Para Kovaľ, `PellCongruencia.lean` trata el corolario 4.1 para la familia completa. Su teorema 3.1 queda fuera del alcance de esa declaración.
- `ejemplos/Testigos.lean` compara conteo de páginas y ecuación de la matriz para las 65 coloraciones públicas. Recorre representantes de las órbitas de pares bajo traslación simultánea, con aritmética entera. Ninguna es perfecta. El menor déficit medio es 5/39 en (8,12) y el mayor es 108/433 en (108,109). Cuatro son equilibradas. En cada una hay dos componentes de igual tamaño, tres cortes comprobados y un certificado de rango pleno módulo 1009.

| Pareja | Tamaño de cada mitad | Rango certificado de Q |
|---|---:|---:|
| (64,65) | 129 | 129 |
| (72,73) | 145 | 145 |
| (80,81) | 161 | 161 |
| (108,109) | 217 | 217 |

- `ejemplos/cocientes.py` repite la muestra al azar de la fila 8 y recorre los 65 testigos. Mide los tres cocientes del teorema 7 que se citan en el problema abierto 4. En la muestra al azar, los mayores son 0,750 para los grados, 1,057 para la norma, 0,333 en los cortes sorteados y 0,200 en los de un punto. En los testigos son 0,074, 1,677 y 0,550, este último en los cortes de un punto.
- `ejemplos/ciclos.py` cuenta uno a uno los ciclos de cuatro que pasan por cada arista y los compara con (28) y (29).

Las instrucciones están en [README.md](README.md). La huella SHA-256 del listado con cabecera y saltos de línea LF es `46cfefdaff376bcd96a1fbc0875611e9012d2f631a7a684a091c5b04beb9e53f`. El archivo [Testigos.sha256](ejemplos/Testigos.sha256) identifica los 65 testigos de [la publicación anterior](https://doi.org/10.5281/zenodo.25735839).

## Tabla 2, fila por fila

La columna de origen identifica los programas del desarrollo. Se consignan sus huellas al final para distinguir versiones. Los programas históricos y los datos de búsqueda se conservan aparte. «Histórico» indica una cifra del registro de desarrollo que la entrega no regenera. Los quince registros consignaron cero desacuerdos. La prueba formal de una proposición y el recuento de una muestra son verificaciones diferentes.

| Fila | Entradas | Casos | Origen y semilla, cuando procede | Alcance de la entrega |
|---:|---|---:|---|---|
| 1 | Hasta 6 puntos, más 20.000 coloraciones aleatorias | 324.794 | prueba_chica, 1 | Histórico |
| 2 | Perfectas con ambos colores, 3 a 7 puntos | 525 | perfectas | Histórico |
| 3 | Identidad (9), hasta 5 puntos y 4.000 adicionales | 13.891 | balance, 2912 | Histórico |
| 4 | 2 ≤ c ≤ 200, 1 ≤ n ≤ 8, salvo (2,1) | 1.591 | familia_pell | Tabla y Contraste |
| 5 | Las dos expresiones (19) y cota absoluta | 1.591 | krein2 | Contraste y prueba general en PellFilters |
| 6 | Grafo de Delsarte, todas las aristas | 29.403 | delsarte | Contraste |
| 7 | Hasta 6 puntos, otras 770 muestras y 5 bipartitas | 34.641 | comprueba_afinado, 20261229 | Histórico |
| 8 | Coloraciones aleatorias y sesgadas de 3 a 89 puntos, filtradas | 267 | comprueba_grande, 2912 | Histórico |
| 9 | Rejilla del paso final del teorema 7 | 154.860 | comprueba_grande | Histórico |
| 10 | Planos de órdenes 3, 5, 7 y valores pares de r | 6 | comprueba_afinado | Histórico, con construcción general en los módulos Plano |
| 11 | Identidad (24), vectores enteros aleatorios | 5.000 | comprueba_seccion9, 11 | Histórico |
| 12 | Censo de 10 puntos por dos procedimientos | 1.270.080 | cuenta10 y todos10 | Histórico |
| 13 | Ecuación (25), corte, componentes y uniones | 2.599 | comprueba_seccion9, 11 | Histórico, con 4 testigos públicos repetidos por separado |
| 14 | Dos mitades, rango pleno o corango 1 | 1.793 | comprueba_seccion9 | Histórico, con 4 rangos certificados de nuevo |
| 15 | Teorema 11, (28) y (29) en 24 grafos regulares al azar de 6 a 18 puntos | 1.760 | ciclos, 2912 | `ejemplos/ciclos.py` |

La fila 13 reúne 2.584 registros de búsqueda, incluidos 62 repetidos, 11 ejemplos de [28] y cuatro de [20]. Hay 156 entradas conexas, 650 con varias componentes pares y 1.793 con dos mitades impares. En estas últimas hay 1.077 de rango pleno y 716 de corango uno. El caso de corango dos se demuestra en Lean sin asumir que se conozca una coloración que lo realice.

## Historical checks

Rows 4–6 can be rerun with the independent integer checker, and row 15 with `ejemplos/ciclos.py`. The quotients in Open Problem 4 can be rerun with `ejemplos/cocientes.py`. The remaining counts document development experiments. The four balanced public witnesses overlap with rows 13–14. The two rows describe a specific sample with repeated records, not a count of isomorphism classes. No observed instance had corank two. The proof covers that case.

## Huellas de procedencia de los controles históricos

Estas huellas identifican los programas y el registro originales. Para comprobar los archivos efectivamente distribuidos se utiliza `SHA256SUMS.txt` en la raíz del ZIP.

```text
23965356d1eb1c0fb15e6adbb228ee1e71838efdfb40cccdc6e79a21fc2eb454  prueba_chica.py
c7b01c58e5cc8261c0a5949bc7d911ad276d2e194358fdb32a1e87df0a00a9d7  perfectas.py
9232c409cca2af28bc2a3ed4abba299ee5887198a3ca9925f93bd50f7079e616  balance.py
2149bb6eec68afe93ec6fc0c7ad41813a8d32f44636db160caea2549289823e5  familia_pell.py
d6366221c25370efa1e8867c3158666e829c251ca0cc184c93439ca8c7eb12b3  delsarte.py
2e120f6fab0198ce741cdeea49a4dc6f4a6840b16052b307f532596c5ce7b9ba  krein2.py
ffbf14ca94952f680a767f9dbdf7e2282a8455ee09657aaa26e44dc783893859  comprueba_afinado.py
4e7bfa0fd9ccde7e940bb48c13bd30b2112611bb9a3eb9e7eff65b482ef3a6fb  comprueba_grande.py
b8f70449de533bc6b0f46e8c7eff89b424c765ddafb3bd8e723ff452d2ca3239  comprueba_seccion9.py
7b35209d93c053df725a5086421a33f4e5acc7af167b14f9d4e474c61dcc643c  salida_seccion9.txt
1d3f4626a4964ee074b1ef16b09be20b2fea39180675a1dc07943640f5f4ca51  cuenta10.c
ae3f19247cbf4821996a8a148c5d4b197559140ed9f487e9891736aa3874b67a  todos10.c
```
