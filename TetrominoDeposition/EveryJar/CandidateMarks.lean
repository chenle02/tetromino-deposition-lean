/-
Le Chen. T:line-variance (c), proof: the split histories and their marks. Book, Chapter 13
(S:jar-more, L:jar-law, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.CandidateTarget
public import TetrominoDeposition.Cell.ProposalClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

theorem jarSplit : JarSplit := by
  intro n hn b K e
  refine ⟨portion_good hn e K, fun i t g => ?_⟩
  have hr : ring (portion e n K) i t ↔
      ring (candidates n) i t ∧ K (i, leftLim (candidates n i) t) = e :=
    stream_ring (candidates_good hn).1 K e
  have hs (h : ring (portion e n K) i t) :
      jarCompress K e b (i, leftLim (portion e n K i) t) = b (i, leftLim (candidates n i) t) :=
    congrArg (fun j => b (i, j)) (slot_of_launch hn K e h)
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨⟨(hr.1 h).1, (hs h).symm.trans hg⟩, (hr.1 h).2⟩
  · rintro ⟨⟨h, hg⟩, he⟩
    have h' := hr.2 ⟨h, he⟩
    exact ⟨h', (hs h').trans hg⟩

lemma jarCompress_meas (e : Bool) :
    Measurable fun p : Bits × Marks => jarCompress p.1 e p.2 := by
  refine Measurable.of_eval fun ⟨i, k⟩ => ?_
  have he : Measurable fun p : ℕ × Marks => p.2 (i, p.1) :=
    measurable_from_prod_countable_right fun l => measurable_pi_apply (i, l)
  exact he.comp (((slot_meas i e k).comp measurable_fst).prodMk measurable_snd)

theorem jarMaskReaders : JarMaskReaders := by
  intro e
  have hm : Measurable candidates := Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply (2 * t)).comp (measurable_pi_apply i)
  exact ((stream_measurable e).comp ((hm.comp measurable_fst.fst).prodMk measurable_snd)).prodMk
    ((jarCompress_meas e).comp (measurable_snd.prodMk measurable_fst.snd))

/-- Independent marks of one law. -/
abbrev jarMarks (μ : Measure Mark) : Measure Marks := Measure.infinitePi fun _ : ℤ × ℕ => μ

lemma jarMarks_iid (μ : Measure Mark) [IsProbabilityMeasure μ] :
    iIndepFun (fun j (b : Marks) => b j) (jarMarks μ) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

lemma jarCompress_law {K : Bits} (h : richMask K) (e : Bool) (μ : Measure Mark)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (jarCompress K e) (jarMarks μ) (jarMarks μ) := by
  refine ⟨(jarCompress_meas e).comp (measurable_const.prodMk measurable_id), ?_⟩
  have he := ((jarMarks_iid μ).precomp (fullIndex_inj h e)).map_fun_eq_infinitePi_map
    (fun z => measurable_pi_apply (fullIndex K e z))
  have hm (z : ℤ × ℕ) : (jarMarks μ).map (fun b => b (fullIndex K e z)) = μ :=
    (eval_preserving μ _).map_eq
  simp_rw [hm] at he
  exact he

lemma jarCompress_pair {K : Bits} (h : richMask K) (μ : Measure Mark) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun b => (jarCompress K true b, jarCompress K false b)) (jarMarks μ)
      ((jarMarks μ).prod (jarMarks μ)) := by
  have h₁ := jarCompress_law h true μ
  have h₂ := jarCompress_law h false μ
  have hi : IndepFun (jarCompress K true) (jarCompress K false) (jarMarks μ) :=
    (regroup (B := id) measurable_id (jarMarks_iid μ) (K := fun _ => ℤ × ℕ)
      (fullIndex K) (fullIndex_joint h)).indepFun (by decide : true ≠ false)
  exact ⟨h₁.measurable.prodMk h₂.measurable, by
    rw [hi.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable,
      h₁.map_eq, h₂.map_eq]⟩

theorem jarMarkLaw : JarMarkLaw :=
  ⟨rich_mask_ae, fun _ h μ _ => jarCompress_pair h μ⟩

end TetrominoDeposition.EveryJar
