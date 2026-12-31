/-
Le Chen. III.1, Chapter 20. The uniform bit and the stopped reader adapt III2/Rule.lean.
Here the joint law must work for an arbitrary independent uniform.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Target
public import TetrominoDeposition.Ring.Join.Follow
public import TetrominoDeposition.Graphical.Selection
public import TetrominoDeposition.Cell.FairMask

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1

open Graphical Cell Ring.Join
def bit (x : ℝ) : Bool := decide (x ≤ 1 / 2)

lemma bit_meas : Measurable bit := by
  have h : bit = fun x => if x ≤ 1/2 then true else false := by
    ext x
    simp [bit]
  rw [h]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma fair : MeasurePreserving bit unif (bernoulliMeasure true false unitInterval.half) := by
  refine ⟨bit_meas,?_⟩
  have : IsProbabilityMeasure (unif.map bit) :=
    (Measure.isProbabilityMeasure_map_iff bit_meas.aemeasurable).mpr inferInstance
  apply ext_iff_measureReal_singleton.mpr
  intro x
  rw [measureReal_def, Measure.map_apply bit_meas (measurableSet_singleton _),
    unif, Measure.restrict_apply (bit_meas (measurableSet_singleton _))]
  cases x
  · have he : bit ⁻¹' {false} ∩ Icc 0 1 = Ioc (1/2 : ℝ) 1 := by
      ext a
      simp [bit]
      intro h _
      linarith
    rw [he,Real.volume_Ioc,ENNReal.toReal_ofReal (by norm_num),
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
    rfl
  · have he : bit ⁻¹' {true} ∩ Icc 0 1 = Icc (0 : ℝ) (1/2) := by
      ext a
      simp [bit]
      constructor
      · rintro ⟨h,h',_⟩
        exact ⟨h',h⟩
      · rintro ⟨h,h'⟩
        exact ⟨h',h,by linarith⟩
    rw [he,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by norm_num),
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    rfl

def pack (f : AnchorPathRule) (l : Time) (d : Bool) (p : Counts × Bool) : ℤ × ℤ :=
  let w := f l d (anchorSlab p.1 0 l 0,p.2)
  (w.sum,w.length)

lemma pack_meas {f : AnchorPathRule} {l : Time}
    (hm : ∀ (d : Bool) (w : List ℤ), MeasurableSet {p | f l d p = w}) (d : Bool) :
    Measurable (pack f l d) := by
  have hr : Measurable fun p : Counts × Bool => (anchorSlab p.1 0 l 0,p.2) := by
    unfold anchorSlab
    fun_prop
  intro A _
  have he : pack f l d ⁻¹' A = {p | ∃ w : List ℤ,
      f l d (anchorSlab p.1 0 l 0,p.2) = w ∧ (w.sum,(w.length : ℤ)) ∈ A} := by
    ext x
    simp [pack]
  rw [he]
  apply test_exists
  intro w
  rw [ofPred_and]
  exact (hr (hm d w)).inter (test_const _)

def readStep (f : AnchorPathRule) (l : Time) (d : Bool) (x : Catalogue × ℝ) : ℤ × ℤ :=
  pack f l d (x.1.1, bit x.2)

lemma readStep_meas {f : AnchorPathRule} {l : Time}
    (hm : ∀ (d : Bool) (w : List ℤ), MeasurableSet {p | f l d p = w}) (d : Bool) :
    Measurable (readStep f l d) :=
  (pack_meas hm d).comp ((measurable_fst.comp measurable_fst).prodMk
    (bit_meas.comp measurable_snd))

lemma readStep_cut (f : AnchorPathRule) (l : Time) (d : Bool) (x x' : Catalogue) (θ : ℝ)
    (h : atCut l x = atCut l x') : readStep f l d (x,θ) = readStep f l d (x',θ) := by
  have ha : anchorSlab x.1 0 l 0 = anchorSlab x'.1 0 l 0 := by
    ext i r
    have eq := congrArg Prod.fst h
    have hr := congrFun (congrFun eq i) r
    have hz := congrFun (congrFun eq i) 0
    simp only [atCut,stopped,min_eq_left (show (0:Time) ≤ l from bot_le)] at hr hz
    simp [anchorSlab,hr,hz]
  simp only [readStep,pack,ha]

abbrev coin := bernoulliMeasure true false unitInterval.half

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {U : Ω → ℝ}

lemma joint_law (h : MarkedClocks 1 P N M) (hu : HasLaw U unif P)
    (hi : IndepFun (fun ω => (N ω,M ω)) U P) :
    IdentDistrib (fun ω => (N ω,bit (U ω))) (Prod.map N (id : Bool → Bool)) P (P.prod coin) := by
  have hb : HasLaw (bit ∘ U) coin P := fair.hasLaw.comp hu
  have hi' : IndepFun N (bit ∘ U) P := hi.comp measurable_fst bit_meas
  refine ⟨h.1.1.aemeasurable.prodMk hb.aemeasurable,
    (h.1.1.prodMap measurable_id).aemeasurable, ?_⟩
  change P.map (fun ω => (N ω,(bit ∘ U) ω)) = _
  rw [hi'.map_prod_eq_prod_map_map h.1.1.aemeasurable hb.aemeasurable, hb.map_eq,
    ← Measure.map_prod_map P coin h.1.1 measurable_id, Measure.map_id]

end TetrominoDeposition.Sh.Crossing.Slab.III1
