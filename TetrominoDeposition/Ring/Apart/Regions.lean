/-
Le Chen. Read a confined connection and a projected low event independently. Book L:rc-apart,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Read
public import TetrominoDeposition.Cell.CutIndependence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift Confined Intervals

open scoped Classical in
private def liftData (L : ℕ) (J : Set ℤ) (D : Cell.Observation → ℕ) :
    Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ J then D ((rep L o.1.1,o.1.2),o.2) else 0

private lemma liftData_meas (L : ℕ) (J : Set ℤ) : Measurable (liftData L J) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ J
  · simp only [liftData,ite_eq_left h]
    exact measurable_pi_apply _
  · simp only [liftData,ite_eq_right h]
    exact measurable_const

private lemma liftData_eq (L : ℕ) (J : Set ℤ) (s t : Time) (n : Counts) (m : Cell.Bits) :
    localData J s t (rep L) n m =
      liftData L J (Cell.region (projected L J s t) (Cell.fieldOf n m)) := by
  classical
  funext o
  rcases o with ⟨⟨z,e⟩,u,v⟩
  dsimp only [localData,Cell.region,liftData,projected]
  by_cases hz : z ∈ J
  · have hp : rep L z ∈ rep L '' J := mem_image_of_mem _ hz
    simp only [ite_eq_left hz,ite_eq_left hp]
  · simp only [ite_eq_right hz]
    by_cases huv : u = v
    · subst v
      simp only [tsub_self,ite_self]
    · have h : ¬ (u ≤ v ∧ Ioc u v ⊆ (∅ : Set Time)) := by
        rintro ⟨hle,hsub⟩
        exact hsub (show v ∈ Ioc u v from ⟨hle.lt_of_ne huv,le_rfl⟩)
      rw [ite_eq_right h]

lemma region_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ}
    {J K : Set ℤ} {E D : Set (Cell.Observation → ℕ)} (hm : MarkedClocks α P N M)
    (hd : Disjoint (rep L '' J) (rep L '' K)) (s t : Time)
    (me : MeasurableSet E) (md : MeasurableSet D) :
    let X := fun ω => Cell.fieldOf (N ω) (M ω)
    let F := X ⁻¹' (Cell.region (projected L J s t) ⁻¹' E)
    let Y := fun ω => localData K s t (rep L) (N ω) (M ω)
    P.real (F ∩ Y ⁻¹' D) = P.real F * P.real (Y ⁻¹' D) := by
  intro X F Y
  have ha (p : Cell.Tag) : Disjoint (projected L J s t p) (projected L K s t p) := by
    classical
    by_cases hj : p.1 ∈ rep L '' J
    · have hk := Set.disjoint_left.mp hd hj
      simp only [projected,ite_eq_left hj,ite_eq_right hk,disjoint_empty]
    · simp only [projected,ite_eq_right hj,empty_disjoint]
  have hi := Cell.region_pair hm _ _ ha
  have hp := hi.measure_inter_preimage_eq_mul E (liftData L K ⁻¹' D)
    me (liftData_meas L K md)
  have hy : Y = liftData L K ∘ Cell.region (projected L K s t) ∘ Cell.clocksOf N M :=
    funext fun ω => liftData_eq L K s t (N ω) (M ω)
  rw [hy]
  have he := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul] at he
  exact he

end TetrominoDeposition.Ring.Separation
