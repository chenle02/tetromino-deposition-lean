/-
Le Chen. B4, the expectation over an independent older profile. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeTrial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}

def gap (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (s : ℝ) (i j : ℤ) :=
  ∫ ω, |chordScore μ N B s 0 i ω - chordScore μ N B s 0 j ω| ∂P

def avg (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (s : ℝ) :=
  ∫ ω, chordScore μ N B s 0 0 ω ∂P

lemma gap_nonneg (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (s : ℝ) (i j : ℤ) : 0 ≤ gap μ P N B s i j :=
  integral_nonneg fun _ => abs_nonneg _

lemma age_same (hc : Inputs μ P N B) (s : ℝ) (z : ℤ) :
    (∫ ω, chordScore μ N B s 0 z ω ∂P) = avg μ P N B s :=
  (same_score hc .output 0 (chordTime μ s) z).integral_eq

/-- The gain from choosing between two old heights is half their mean separation. -/
lemma age_max (hc : Inputs μ P N B) (s : ℝ) (i j : ℤ) :
    (∫ ω, max (chordScore μ N B s 0 i ω) (chordScore μ N B s 0 j ω) ∂P) =
      avg μ P N B s + gap μ P N B s i j / 2 := by
  let f := chordScore μ N B s 0 i
  let g := chordScore μ N B s 0 j
  have hf : Integrable f P := age_int hc s i
  have hg : Integrable g P := age_int hc s j
  have h ω : max (f ω) (g ω) = (f ω + g ω + |f ω - g ω|)/2 := by
    rcases le_total (f ω) (g ω) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change (∫ ω, max (f ω) (g ω) ∂P) = _
  simp only [h]
  have hs : Integrable (fun ω => f ω + g ω) P := hf.add hg
  have hd : Integrable (fun ω => |f ω - g ω|) P := (hf.sub hg).abs
  rw [integral_div,integral_add hs hd,integral_add hf hg]
  have e₁ : ∫ ω, f ω ∂P = avg μ P N B s := age_same hc s i
  have e₂ : ∫ ω, g ω ∂P = avg μ P N B s := age_same hc s j
  rw [e₁,e₂]
  change (avg μ P N B s + avg μ P N B s + gap μ P N B s i j)/2 = _
  ring

namespace Trial

/-- The two outputs use the same fresh catalogue, independent of the older profile. -/
lemma law (hc : Inputs μ P N B) (a : Time) :
    IdentDistrib (cutPair a ∘ recordOf N B)
      (Prod.map (atCut a ∘ recordOf N B) (recordOf N B)) P (P.prod P) := by
  have hm := record_meas hc
  have ha := (atCut_meas a).comp hm
  exact ⟨((cutPair_meas a).comp hm).aemeasurable,(ha.prodMap hm).aemeasurable,
    (cut_joint hc a).trans (Measure.map_prod_map P P ha hm)⟩

lemma mass (hc : Inputs μ P N B) {t : Time} {i j : ℤ} {L : ℝ}
    (hi : AtLeast P (1-1/4) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t i 0 = ↑q ∧ L ≤ q)
    (hj : AtLeast P (1-1/4) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t j 0 = ↑q ∧ L ≤ q) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1/2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → recordOf N B ω ∈ offer t i L ∩ offer t j L := by
  obtain ⟨A,hA,pA,hi⟩ := hi
  obtain ⟨D,hD,pD,hj⟩ := hj
  refine ⟨A ∩ D,hA.inter hD,?_,?_⟩
  · linarith only [measureReal_union_add_inter (μ := P) (s := A) hD,
      measureReal_le_one (μ := P) (s := A ∪ D),pA,pD]
  filter_upwards [search_event hc.1] with ω hω he
  exact ⟨(offer_iff hω.1).mpr (hi ω he.1),(offer_iff hω.1).mpr (hj ω he.2)⟩

lemma inner (hc : Inputs μ P N B) (s : ℝ) (t : Time) (i j : ℤ) (L : ℝ) (R : Catalogue) :
    (∫ ω, trial (chordTime μ s) t i j L (atCut (chordTime μ s) (recordOf N B ω),R) ∂P) =
      avg μ P N B s +
        if R ∈ offer t i L ∩ offer t j L then gap μ P N B s i j / 2 else 0 := by
  by_cases h : R ∈ offer t i L ∩ offer t j L
  · rw [ite_eq_left h,← age_max hc]
    refine integral_congr_ae ?_
    filter_upwards [search_event hc.1] with ω hω
    simp only [trial,ite_eq_left h,recordOf,flat_past hω.1 hω.2,chordScore,scoreFromZero]
  · rw [ite_eq_right h,add_zero,← age_same hc s (start t R)]
    refine integral_congr_ae ?_
    filter_upwards [search_event hc.1] with ω hω
    simp only [trial,ite_eq_right h,recordOf,flat_past hω.1 hω.2,chordScore,scoreFromZero]

lemma lower (hc : Inputs μ P N B) (s : ℝ) {t : Time} {i j : ℤ} {L : ℝ}
    (hi : AtLeast P (1-1/4) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t i 0 = ↑q ∧ L ≤ q)
    (hj : AtLeast P (1-1/4) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t j 0 = ↑q ∧ L ≤ q)
    (ht : Integrable (trial (chordTime μ s) t i j L ∘ cutPair (chordTime μ s) ∘ recordOf N B) P) :
    avg μ P N B s + gap μ P N B s i j / 4 ≤
      ∫ ω, trial (chordTime μ s) t i j L (cutPair (chordTime μ s) (recordOf N B ω)) ∂P := by
  let a := chordTime μ s
  let f := trial a t i j L ∘ Prod.map (atCut a ∘ recordOf N B) (recordOf N B)
  have hl := (law hc a).comp (trial_meas a t i j L)
  have hf : Integrable f (P.prod P) := hl.integrable_iff.mp ht
  obtain ⟨E,hE,hp,he⟩ := mass hc hi hj
  let m := avg μ P N B s
  let g := gap μ P N B s i j
  have hg : 0 ≤ g := gap_nonneg μ P N B s i j
  have hI : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator hE
  have he' : m + P.real E * (g/2) ≤ ∫ p, f p ∂P.prod P := by
    have hm : m = ∫ _ : Ω, m ∂P := by simp
    rw [integral_prod_symm _ hf,← integral_indicator_one hE,← integral_mul_const,hm]
    rw [← integral_add (integrable_const m) (hI.mul_const _)]
    refine integral_mono_ae ((integrable_const m).add (hI.mul_const _)) hf.integral_prod_right ?_
    filter_upwards [he] with ω hω
    change m + E.indicator 1 ω * (g/2) ≤
      ∫ x, trial a t i j L (atCut a (recordOf N B x),recordOf N B ω) ∂P
    rw [inner hc s t i j L]
    by_cases e : ω ∈ E
    · rw [indicator_of_mem e,ite_eq_left (hω e)]
      simp [m,g]
    · rw [indicator_of_notMem e,zero_mul,add_zero]
      exact le_add_of_nonneg_right (by split <;> first | exact div_nonneg hg (by norm_num) | exact le_rfl)
  refine le_trans ?_ (he'.trans_eq hl.integral_eq.symm)
  change m + g/4 ≤ m + P.real E * (g/2)
  linarith only [mul_le_mul_of_nonneg_right hp hg]

end Trial

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
