import Ciclos
import ClasificacionTeoremas
import Familia
import PellCongruencia
import ExtremosBipartito
import PlanoCuerpo
import PlanoExtremo
import Multiplicidad
import EspejoComponentes

/-!
# Correspondencia entre los once enunciados y sus pruebas
Las dos comprobaciones numéricas se ejecutan aparte. En este índice
cada grupo consulta los axiomas de los resultados que usa el artículo.
-/

open BookMatrix

-- 1. Identidad y criterio por arista.
#print axioms BookMatrix.gram
#print axioms BookMatrix.criterion
-- 2. Igualdad y perfección.
#print axioms BookMatrix.perfect_iff
-- 3. Alternativas y regularidad fuerte.
#print axioms BookMatrix.classification
#print axioms BookMatrix.srg_above
-- 4. Exceso.
#print axioms BookMatrix.excess
#print axioms BookMatrix.excess_equality
-- 5. Equivalencia entre las cotas uniformes.
#print axioms BookMatrix.bounded_iff
-- 6. Parámetros, equivalencia de existencia e infinitud.
#print axioms BookMatrix.Pell.theorem6
#print axioms BookMatrix.Pell.infinitely_many
#print axioms BookMatrix.Pell.koval
-- 7. Las tres cotas y las construcciones de orden.
#print axioms BookMatrix.degrees_sharp
#print axioms BookMatrix.order_sharp
#print axioms BookMatrix.discrepancy_sharp
#print axioms BookMatrix.Affine.affine_square
#print axioms BookMatrix.Affine.unbounded_orders
#print axioms BookMatrix.Affine.OrderWitness.real_bounds
#print axioms BookMatrix.Affine.doubled_max
#print axioms BookMatrix.Sharpness.norm_lower
#print axioms BookMatrix.Sharpness.cut_lower
#print axioms BookMatrix.Sharpness.degree_lower
#print axioms BookMatrix.Sharpness.counterexample
-- 8. La energía y los valores propios extremos del intervalo prohibido.
#print axioms BookMatrix.energy_all
#print axioms BookMatrix.lap_square
#print axioms BookMatrix.count_by_multiplicity
-- 9. Componentes conexas.
#print axioms BookMatrix.sees_union
#print axioms BookMatrix.trichotomy
#print axioms BookMatrix.halves_need_even
-- 10. Dos componentes y rango deficiente en hasta dos unidades.
#print axioms BookMatrix.mirror_two
#print axioms BookMatrix.theorem10
#print axioms BookMatrix.theorem10_components

-- 11. Ciclos de cuatro y variación por la arista invertida.
#print axioms BookMatrix.Level.missing
#print axioms BookMatrix.four_cycle_law
#print axioms BookMatrix.cube_law
#print axioms BookMatrix.even_le_odd
#print axioms BookMatrix.flip_swaps
#print axioms BookMatrix.well
#print axioms BookMatrix.cube_sign
#print axioms BookMatrix.Balanced.toLevel
