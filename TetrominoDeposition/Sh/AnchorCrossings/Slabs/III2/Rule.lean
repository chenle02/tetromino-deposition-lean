/- Le Chen. III.2, Chapter 20. Read a single Q10 word using a fair bit of one independent
uniform. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Middle
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Graphical Cell Ring.Join Real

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

def pick {Ω : Type*} (k : ℕ) : Ω × (ℕ → ℝ) → Ω × Bool :=
  Prod.map id (fun θ => bit (θ k))

lemma pick_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) : MeasurePreserving (pick k) (P.prod coins)
      (P.prod (bernoulliMeasure true false unitInterval.half)) := by
  have ev : MeasurePreserving (fun u : ℕ → ℝ => u k) coins unif :=
    ⟨measurable_pi_apply k,Measure.infinitePi_map_eval _ k⟩
  exact (MeasurePreserving.id P).prod (fair.comp ev)

def readStep (f : AnchorPathRule) (l : Time) (d : Bool) (x : Catalogue × ℝ) : ℤ × ℤ :=
  let w := f l d (anchorSlab x.1.1 0 l 0,bit x.2)
  (w.sum,w.length)

lemma readStep_meas {f : AnchorPathRule} {l : Time}
    (hm : ∀ (d : Bool) (w : List ℤ), MeasurableSet {p | f l d p = w}) (d : Bool) :
    Measurable (readStep f l d) := by
  have hr : Measurable fun x : Catalogue × ℝ =>
      (anchorSlab x.1.1 0 l 0,bit x.2) := by
    apply Measurable.prodMk _ (bit_meas.comp measurable_snd)
    unfold anchorSlab
    fun_prop
  intro A _
  have he : readStep f l d ⁻¹' A = {x | ∃ w : List ℤ,
      f l d (anchorSlab x.1.1 0 l 0,bit x.2) = w ∧ (w.sum,(w.length : ℤ)) ∈ A} := by
    ext x
    simp [readStep]
  rw [he]
  apply test_exists
  intro w
  rw [ofPred_and]
  exact (hr (hm d w)).inter (test_const _)

lemma readStep_cut (f : AnchorPathRule) (l : Time) (d : Bool) (x x' : Catalogue) (θ : ℝ)
    (h : atCut l x = atCut l x') : readStep f l d (x,θ) = readStep f l d (x',θ) := by
  have ha : anchorSlab x.1 0 l 0 = anchorSlab x'.1 0 l 0 := by
    ext i r
    have eq := congrArg Prod.fst h
    have hr := congrFun (congrFun eq i) r
    have hz := congrFun (congrFun eq i) 0
    simp only [atCut,stopped,min_eq_left (show (0:Time) ≤ l from bot_le)] at hr hz
    simp [anchorSlab,hr,hz]
  simp only [readStep,ha]

lemma readStep_site (f : AnchorPathRule) (n : Counts) (m : Marks) (l a : Time) (p : ℤ)
    (θ : ℝ) (d : Bool) :
    readStep f l d (resumeAt a (shiftCat p (n,m)),θ) =
      let w := f l d (anchorSlab n a l p,bit θ)
      (w.sum,(w.length : ℤ)) := by
  have he : anchorSlab (resumeAt a (shiftCat p (n,m))).1 0 l 0 = anchorSlab n a l p := by
    ext i r
    simp [anchorSlab,resumeAt,shiftCat,shift]
  simp only [readStep,he]

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
