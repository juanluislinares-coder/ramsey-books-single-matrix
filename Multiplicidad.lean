import Bloques
import Componentes
import MultiplicidadEspacios

/-! # Conteo de componentes por multiplicidades
El espacio fijo de T² está formado exactamente por las funciones constantes
en cada componente del grafo de los déficits positivos. -/

namespace BookMatrix
open Matrix Finset Module Module.End WithLp
variable {V : Type} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 1500000

theorem square_fixed_iff (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (av : Avoids a b r) (ρ : ℤ) (bal : Balanced a b r ρ) (x : V → ℝ) :
    let A := blockT ((b:ℤ) - a) r id id
    A *ᵥ (A *ᵥ x) = x ↔ ∀ i j, u a b r i j ≠ 0 → x i = x j := by
  intro A
  constructor
  · intro fix
    have symm : Aᵀ = A := by
      ext i j
      exact congrArg Int.cast (T_symm _ hr j i)
    have h := congrArg (fun y : V → ℝ => x ⬝ᵥ y) fix
    change x ⬝ᵥ A *ᵥ A *ᵥ x = x ⬝ᵥ x at h
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, symm] at h
    apply (keeps_iff a b r hr bal.card av ρ bal.sign bal.level x).mp
    change ∑ i, (A *ᵥ x) i ^ 2 = ∑ i, x i ^ 2
    simp only [pow_two]
    exact h
  · intro constant
    have sq (i j : V) : (A * A) i j =
        (if i = j then 1 else 0) + 4 * (weightedL a b r i j : ℝ) := by
      have h := lap_square a b r hr bal.card ρ bal.sign bal.row i j
      have hc := congrArg (fun k : ℤ => (k : ℝ)) h
      unfold Q at hc
      simpa [A, blockT, Matrix.mul_apply, apply_ite Int.cast] using hc
    have lap (i : V) : ∑ j, (weightedL a b r i j : ℝ) * x j = 0 := by
      have mul (j : V) : (u a b r i j : ℝ) * x j = (u a b r i j : ℝ) * x i := by
        by_cases h : u a b r i j = 0
        · simp [h]
        · rw [constant i j h]
      simp only [weightedL, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, Int.cast_sum,
        sub_mul, ite_mul, zero_mul, sum_sub_distrib, mul]
      rw [sum_ite_eq, if_pos (mem_univ i), ← sum_mul, sub_self]
    rw [mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, sq, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib, mul_assoc, ← mul_sum, lap, mul_zero, add_zero]
    simp

/-- La suma de las multiplicidades algebraicas de +1 y −1 coincide
con el número de componentes, incluidos los vértices aislados. -/
theorem count_by_multiplicity (a b : ℕ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (av : Avoids a b r) (ρ : ℤ) (bal : Balanced a b r ρ) :
    let A := blockT ((b:ℤ) - a) r id id
    A.charpoly.rootMultiplicity 1 + A.charpoly.rootMultiplicity (-1) =
      Nat.card (deficitGraph a b r hr).ConnectedComponent := by
  classical
  intro A
  have symm : Aᵀ = A := by
    ext i j
    exact congrArg Int.cast (T_symm _ hr j i)
  rw [roots_of_square A symm]
  let G := deficitGraph a b r hr
  let S := eigenspace (A.toEuclideanLin ^ 2) 1
  have fixed (x : EuclideanSpace ℝ V) :
      x ∈ S ↔ ∀ i j, u a b r i j ≠ 0 → x i = x j := by
    unfold S
    rw [mem_eigenspace_iff, one_smul, pow_two, Module.End.mul_apply]
    change toLp 2 (A *ᵥ (A *ᵥ ofLp x)) = toLp 2 (ofLp x) ↔ _
    rw [(WithLp.toLp_injective 2).eq_iff]
    exact square_fixed_iff a b r hr av ρ bal _
  have pull (g : G.ConnectedComponent → ℝ) :
      toLp 2 (fun i => g (G.connectedComponentMk i)) ∈ S := by
    apply (fixed _).mpr
    intro i j ne
    have adj : G.Adj i j :=
      lt_of_le_of_ne (deficit_nonneg a b r av i j) (Ne.symm ne)
    exact congrArg g (SimpleGraph.ConnectedComponent.sound adj.reachable)
  let F : (G.ConnectedComponent → ℝ) →ₗ[ℝ] S := {
    toFun := fun g => ⟨_,pull g⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    intro f g h
    funext C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact congrArg (fun x : S => x.val v) h
  have surj : Function.Surjective F := by
    intro y
    choose representative h using (fun C : G.ConnectedComponent => C.exists_rep)
    have same : ∀ i j : V, G.Reachable i j → y.val i = y.val j := by
      intro i j h
      obtain ⟨w⟩ := h
      induction w with
      | nil => rfl
      | cons edge _ ih =>
        exact ((fixed _).mp y.property _ _ (ne_of_gt edge)).trans ih
    refine ⟨fun C => y.val (representative C), ?_⟩
    apply Subtype.ext
    ext i
    exact same _ _ (SimpleGraph.ConnectedComponent.exact (h (G.connectedComponentMk i)))
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have eq := (LinearEquiv.ofBijective F ⟨inj,surj⟩).finrank_eq
  rw [finrank_pi] at eq
  exact eq.symm.trans Nat.card_eq_fintype_card.symm

end BookMatrix
#print axioms BookMatrix.square_fixed_iff
#print axioms BookMatrix.count_by_multiplicity
