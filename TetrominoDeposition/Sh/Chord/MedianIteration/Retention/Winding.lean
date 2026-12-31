/-
Le Chen. P:sh-chord A4b. Marked launches under moving translations. Book, Chapters 14 and 20.
Adapted from Cell/WindIdentities, EarlyEvents, SlideEvents, WindEvents, NullCrossings and
StripAgreementUnwind.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Refresh
public import TetrominoDeposition.Cell.NullCrossings

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (SlideList kick kickAt undoSlides)
open MarkReplace (early late roll slide excerpt slide_mp slide_early slide_late slide_middle)

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {f g : Film} {r t s l : Time} {z p : ℤ} {e : Mark}

abbrev fired (f : Film) (z : ℤ) (r : Time) (e : Mark) :=
  fires (frames f) (tape f).2 z r e

lemma fire_roll (f : Film) (z p : ℤ) (r : Time) (e : Mark) :
    fired (roll p f) (z+p) r e ↔ fired f z r e := by
  change fired f (z+p+ -p) r e ↔ _
  rw [show z+p+ -p = z by omega]

lemma min_before (f : Film) (z : ℤ) (hr : 0 < r) (ht : r ≤ t) :
    leftLim (fun u => frames f z (min u t)) r = leftLim (frames f z) r := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hr⟩
  apply leftLim_eq_of_tendsto
  refine ((f.property z).2.1.tendsto_leftLim r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact congrArg (frames f z) (min_eq_left (le_trans (le_of_lt (show u < r from hu)) ht)).symm

lemma fire_early (f : Film) (hr : 0 < r) (ht : r ≤ t) :
    fired (early t f) z r e ↔ fired f z r e := by
  change (0 < r ∧ leftLim (fun u => frames f z (min u t)) r <
    frames f z (min r t)) ∧
    (if leftLim (fun u => frames f z (min u t)) r < frames f z t then
        (tape f).2 (z,leftLim (fun u => frames f z (min u t)) r) else (19,false)) = e ↔ _
  rw [min_before f z hr ht,min_eq_left ht]
  apply and_congr_right
  intro h
  have hy : leftLim (frames f z) r < frames f z t :=
    lt_of_lt_of_le h.2 ((f.property z).2.1 ht)
  rw [ite_eq_left hy]

lemma fire_late (hf : regular (frames f)) (hr : t < r) :
    fired (late t f) z (r-t) e ↔ fired f z r e := by
  have h : fired (late t f) z (r-t) e ↔ fired f z (t+(r-t)) e :=
    resume_fire hf (tsub_pos_of_lt hr)
  rwa [add_tsub_cancel_of_le hr.le] at h

lemma fire_excerpt (hf : regular (frames f)) (hr : t < r) (hs : r ≤ t+s) :
    fired (excerpt t s f) z (r-t) e ↔ fired f z r e :=
  (fire_early (late t f) (tsub_pos_of_lt hr)
    (tsub_le_iff_right.mpr (by rwa [add_comm]))).trans (fire_late hf hr)

lemma fire_slide (hf : regular (frames f))
    (hg : regular (frames (slide t s p f))) (hr : 0 < r) :
    fired (slide t s p f) (z+kick t s p r) r e ↔ fired f z r e := by
  by_cases h : t < r
  · by_cases h' : r ≤ t+s
    · rw [kick,ite_eq_left ⟨h,h'⟩,← fire_excerpt hg h h',slide_middle t s p f,
        fire_roll (excerpt t s f),fire_excerpt hf h h']
    rw [kick,ite_eq_right (fun a => h' a.2),add_zero,← fire_late hg (lt_of_not_ge h'),
      slide_late t s p f,fire_late hf (lt_of_not_ge h')]
  rw [kick,ite_eq_right (fun a => h a.1),add_zero,← fire_early (slide t s p f) hr (le_of_not_gt h),
    slide_early t s p f,fire_early f hr (le_of_not_gt h)]

lemma fire_wind (hc : Inputs μ ρ frames flags) (v : SlideList) :
    ∀ᵐ f ∂ρ, ∀ r : Time, 0 < r → ∀ (z : ℤ) (e : Mark),
      fired (windFilm v f) (z+kickAt v r) r e ↔ fired f z r e := by
  have := law_instance ρ
  induction v with
  | nil => exact Eventually.of_forall fun f r _ z e => by rw [windFilm,kickAt,add_zero]
  | cons a v ih =>
    obtain ⟨t,s,p⟩ := a
    have hm : MeasurePreserving (fun f : Film => (show Film from slide t s p f)) ρ ρ := slide_mp hc t s p
    have hq := hm.quasiMeasurePreserving
    filter_upwards [regular_ae hc.1,hq.ae (regular_ae hc.1),hq.ae ih] with f hf hg he
    intro r hr z e
    rw [windFilm,kickAt,← add_assoc,he r hr,fire_slide hf hg hr]

lemma quiet_set (hc : Inputs μ ρ frames flags) (K : Finset Time) :
    ∀ᵐ f ∂ρ, ∀ r ∈ K, ∀ z : ℤ, ¬ring (frames f) z r := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K _ ih =>
    have h : ∀ᵐ f ∂ρ, ∀ z, ¬ring (frames f) z a :=
      ae_all_iff.mpr fun i => quiet_at hc.1 i a
    filter_upwards [ih,h] with f hf ha
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ha
    exact hf r hr

lemma wind_outside (hc : Inputs μ ρ frames flags)
    {v : SlideList} {K : Finset Time} {d : Time → ℤ}
    (he : ∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = d r) :
    ∀ᵐ f ∂ρ, ∀ r ∈ Ioc 0 l, ∀ (z : ℤ) (e : Mark),
      fired (windFilm v f) (z+d r) r e ↔ fired f z r e := by
  filter_upwards [fire_wind hc v,quiet_set hc K] with f hf hq
  intro r hr z e
  by_cases h : r ∈ K
  · specialize hq r h
    have hw := hf r hr.1 (z+d r-kickAt v r) e
    rw [sub_add_cancel] at hw
    exact hw.trans (iff_of_false (fun h => hq _ h.1) (fun h => hq _ h.1))
  rw [← he r hr h]
  exact hf r hr.1 z e

/-- All local times, including the possible floor crossings. -/
def aligned (l : Time) (v : SlideList) (c ν : ℝ) (g : Film) : Prop :=
  ∀ r ∈ Ioc 0 l, ∀ (z : ℤ) (e : Mark),
    fired (windFilm (undoSlides v) g) z r e ↔ fired g (z+⌊c+ν*r⌋) r e

lemma aligned_ae (hc : Inputs μ ρ frames flags) {l : Time} {v : SlideList}
    {K : Finset Time} {c ν : ℝ}
    (hk : ∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) :
    ∀ᵐ g ∂ρ, aligned l v c ν g := by
  have hw := wind_outside hc (d := fun r => ⌊c+ν*r⌋) hk
  filter_upwards [(winds_mp hc (undoSlides v)).quasiMeasurePreserving.ae hw] with g hg
  intro r hr z e
  have h := hg r hr z e
  rw [wind_undo] at h
  exact h.symm

end TetrominoDeposition.Sh.Link.Marked
