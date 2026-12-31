/-
Le Chen. The tilted maximum from any site and any place on the axis has the tail of
F_t(h). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.TiltBins
public import TetrominoDeposition.Shells.Tilted.Passage
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.FilmModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Graphical (Counts good Time)
open Diameter

universe u

/-- `score_greatest` from the output z, one half. -/
lemma score_above {n : Counts} (hn : good n) (b : Cell.Bits) (X : Cell.RecordZ)
    (t : Time) (h : ℝ) (z : ℤ) {p : History}
    (hp : panel (-(t:ℝ)) t (X,Cell.storeField (Cell.fieldOf n b)) p) (hs : p.start = z) :
    h*p.displacement+p.reward ≤ Cell.lineScore n (Cell.marks b) z (Cell.initialWindow t) .output h := by
  have hset := (passageAgreement n hn b X 0 t zero_le z).1
  have hmax := Cell.profile_max (b := Cell.marks b) (s := 0) (t := t) (y := z) hn
    (fun x : ℤ => h*(x:ℝ))
  have haff := Cell.affine_height hn (Cell.marks b) t z h
  have hp' : p.Across (X,Cell.storeField (Cell.fieldOf n b)) none
      (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := by
    simpa only [panel,neg_add_cancel,NNReal.coe_zero,neg_zero] using hp
  have hw : (p.word,p.finish,p.reward) ∈ Graphical.routes n (Cell.marks b) 0 t z := by
    rw [← hset]
    exact ⟨p,hp',hs,rfl⟩
  have := hmax.2 (mem_image_of_mem _ hw)
  simp only [Cell.offer] at this
  rw [← haff,History.displacement,hs,Int.cast_sub]
  linarith

/-- The scores h d - cost of the paths of duration t from the site z at the place a. -/
theorem start_tail {α : unitInterval} (hα : 0 < (α:ℝ)) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks α P N M) (v : ℝ → ℝ) (a h u : ℝ) (z : ℤ) (t : Time) :
    (P.prod P).real {w | ∃ q : History,
      panel a t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧ q.start = z ∧
        u < h*q.displacement-q.cost (v 0)} ≤ P.real {ω | u < excess N M v h t ω} := by
  let g := Cell.stored N M
  have hs : Measurable g := Cell.stored_meas hm
  have hf : Measurable (Prod.map g g) := hs.prodMap hs
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map g g w) :=
    (lineInput.{u}.2.2 α hα Ω P N M hm).mono fun _ k => k.1
  have hset : ∀ (a : ℝ) (X : AxisZ), (∃ q : History, panel a t X q ∧ q.start = z ∧
      u < h*q.displacement-q.cost (v 0)) ↔ Over (v 0) h 0 1 1 a t z u X := fun a X => by
    refine exists_congr fun q => and_congr_right fun _ => and_congr ?_ (by simp)
    rw [mem_Ico]
    constructor
    · rintro rfl
      exact ⟨le_rfl,by linarith⟩
    · rintro ⟨h₁,h₂⟩
      have h₁ : z ≤ q.start := by exact_mod_cast h₁
      have h₂ : q.start < z+1 := by exact_mod_cast h₂
      omega
  simp only [hset]
  obtain ⟨K,-,hK,hP⟩ := axisShift.{u}
  have mp := (hP α Ω P N M hm (a+t) 0).1
  obtain ⟨A,hA⟩ := over_reader (v 0) h 0 1 1 (-t) t z u
  have hmu : (P.prod P).map (Prod.map g g) = (P.map g).prod (P.map g) :=
    (Measure.map_prod_map P P hs hs).symm
  have e₁ : {w | Over (v 0) h 0 1 1 a t z u (Prod.map g g w)} =ᵐ[P.prod P]
      (fun w => K (a+t) 0 (Prod.map g g w)) ⁻¹' A := by
    filter_upwards [hr] with w hw
    have hk := hK (a+t) 0 _ hw
    refine Iff.trans ?_ (hA.2 _ hk.1).symm
    refine over_iff panelShift t.coe_nonneg fun r hr z => ?_
    obtain ⟨i,e⟩ := z
    have := hk.2 (-t+r) i e
    rw [add_zero,show -(t:ℝ) + r + (a+t) = a + r by ring] at this
    rw [this]
    have h₁ : r < (t:ℝ) := hr.2
    exact ⟨fun q => ⟨by linarith,q⟩,fun q => q.2⟩
  have e₂ : {w | Over (v 0) h 0 1 1 (-t) t z u (Prod.map g g w)} =ᵐ[P.prod P]
      (Prod.map g g) ⁻¹' A := by
    filter_upwards [hr] with w hw
    exact (hA.2 _ hw).symm
  have e₃ : (P.prod P).real {w | Over (v 0) h 0 1 1 a t z u (Prod.map g g w)} =
      (P.prod P).real {w | Over (v 0) h 0 1 1 (-t) t z u (Prod.map g g w)} := by
    rw [measureReal_congr e₁,measureReal_congr e₂,measureReal_def,measureReal_def,
      ← Measure.map_apply hf hA.1,hmu,← mp.measure_preimage hA.1.nullMeasurableSet,← hmu,
      Measure.map_apply hf (mp.measurable hA.1)]
    rfl
  rw [e₃]
  let F := Cell.scoreFromZero N (Cell.marks ∘ M) .output h z t
  have hid : IdentDistrib F (Cell.scoreFromZero N (Cell.marks ∘ M) .output h 0 t) P P :=
    Cell.same_score (Cell.cell_inputs hm) _ _ _ _
  have hnull : NullMeasurableSet {ω | u+(t:ℝ)*v 0 < F ω} P :=
    nullMeasurableSet_lt aemeasurable_const hid.aemeasurable_fst
  have e₄ : P.real {ω | u+(t:ℝ)*v 0 < F ω} = P.real {ω | u < excess N M v h t ω} := by
    have h₁ := hid.measure_mem_eq (measurableSet_Ioi (a := u+(t:ℝ)*v 0))
    rw [measureReal_def,measureReal_def]
    refine congrArg ENNReal.toReal (h₁.trans (congrArg P ?_))
    ext ω
    change u+(t:ℝ)*v 0 < _ ↔ u < _-(t:ℝ)*v 0
    exact lt_sub_iff_add_lt.symm
  rw [← e₄]
  have hprod : (P.prod P).real (univ ×ˢ {ω | u+(t:ℝ)*v 0 < F ω}) =
      P.real {ω | u+(t:ℝ)*v 0 < F ω} := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  rw [← hprod]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    ((Cell.search_event hm.1).mono fun _ h => h.1)] with w hw hE
  obtain ⟨q,hq,hz,hu⟩ := (hset _ _).mpr hE
  refine ⟨mem_univ _,?_⟩
  have h₁ := score_above hw (M w.2) (g w.1) t h z hq hz
  rw [History.cost,panel_duration hq] at hu
  change u+(t:ℝ)*v 0 < Cell.lineScore (N w.2) (Cell.marks (M w.2)) z _ .output h
  linarith

end TetrominoDeposition.Shells.Tilted
