/-
Le Chen. S6 insertion. Association on the positive reference band. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Target
public import TetrominoDeposition.Shells.Insertion.ReadDecode
public import TetrominoDeposition.Shells.Selected.FreshCorrelation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
  {read : Reader} {b : Band} {r : Request}

def Upward (b : Band) (E : Set Code) :=
  ∀ x y, Proper b x → Proper b y → Extends x y → x ∈ E → y ∈ E

lemma extract_meas (he : Extraction read) (hb : 0 < b.span) (o : Origin) :
    Measurable (read b o) :=
  (he _ hb).1.comp ((measurable_const (a := o)).prodMk measurable_id)

lemma positive_preimage (he : Extraction read) (hb : 0 < b.span) (E : Set Code) :
    Selected.PositiveHalf (read b (0,0) ⁻¹' E) := by
  intro x y f hx hy hf
  obtain ⟨hy',hy'',_⟩ := (he b hb).2 (0,0) _ (hx.axis hy)
  obtain ⟨hf',hf'',_⟩ := (he b hb).2 (0,0) _ (hx.axis hf)
  have heq : read b (0,0) (x,y) = read b (0,0) (x,f) := by
    apply Common.proper_ext hy' hf'
    intro t z
    rw [hy'',hf'']
    refine and_congr_right fun ht => and_congr_right fun _ => ?_
    simp only [zero_add,Launch,ite_eq_left ht.1]
  rw [mem_preimage,mem_preimage,heq]

lemma upward_preimage (he : Extraction read) (hb : 0 < b.span)
    {E : Set Code} (hu : Upward b E) : Selected.Rises (read b (0,0) ⁻¹' E) := by
  intro X Y hx hy u z _ ha
  obtain ⟨hx',hx'',_⟩ := (he b hb).2 (0,0) _ hx
  obtain ⟨hy',hy'',_⟩ := (he b hb).2 (0,0) _ hy
  apply hu _ _ hx' hy'
  intro t w ht
  obtain ⟨ht,hw,h⟩ := (hx'' t w).mp ht
  exact (hy'' t w).mpr ⟨ht,hw,(ha _ _).mpr (.inl h)⟩

lemma reference_pair (h : MarkedClocks α P N B) (he : Extraction read)
    (hb : 0 < b.span) {E F : Set Code} (hm : MeasurableSet E) (hn : MeasurableSet F)
    (hu : Upward b E) (hv : Upward b F) :
    let Q := P.map (Cell.stored N B)
    let ν := localLaw (Q.prod Q) read b
    ν.real E * ν.real F ≤ ν.real (E ∩ F) := by
  obtain ⟨ω,hω⟩ := (Selected.good_half_ae h).exists
  have hr := extract_meas he hb (0,0)
  dsimp only [localLaw,Measure.real]
  rw [Measure.map_apply hr hm,Measure.map_apply hr hn,Measure.map_apply hr (hm.inter hn)]
  rw [← Measure.real,← Measure.real,← Measure.real]
  rw [← Selected.fresh_mass h hω (hm.preimage hr) (positive_preimage he hb E),
    ← Selected.fresh_mass h hω (hn.preimage hr) (positive_preimage he hb F),
    ← Selected.fresh_mass h hω ((hm.inter hn).preimage hr) (positive_preimage he hb (E ∩ F))]
  refine Cell.increasing_pair h ?_ ?_ (Selected.fresh_up h hω (upward_preimage he hb hu))
    (Selected.fresh_up h hω (upward_preimage he hb hv))
  · exact (hm.preimage hr).preimage (Cell.store_meas.prodMk measurable_const)
  · exact (hn.preimage hr).preimage (Cell.store_meas.prodMk measurable_const)

end TetrominoDeposition.Shells.Insertion
