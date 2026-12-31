/-
Le Chen. Translation invariance of a `SlopeLimit` (the first `HasLaw` of `SlopeInvariant`). At
every age the pinned profile is read from the score field, which is shift-stationary
(`ScoreLaws`); re-pinning a shifted pinned profile is the pinned profile of the shifted field.
So the time averages of G ∘ (repin ∘ shift i) and of G coincide, and so do their limits;
`law_eq_of_cylinder` concludes. Book, Chapter 14 (I2).
-/
module

public import TetrominoDeposition.Speed.SlopeTest
public import TetrominoDeposition.Speed.CylinderLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The pinned profile read from a score field at age t and slope u. -/
def pinnedOf (t u : ℝ) (T : ScoreField) : Profile ℝ := fun j =>
  X.d * ((T j (X.slab 0 t) .output (u / X.d)).1 - (T 0 (X.slab 0 t) .output (u / X.d)).1)

lemma pinnedOf_measurable (t u : ℝ) : Measurable (pinnedOf X t u) :=
  Measurable.of_eval fun j => by unfold pinnedOf; fun_prop

lemma slopeProfile_pinned (u t : ℝ) (ω : Ω) :
    slopeProfile X u t ω = pinnedOf X t u (scores (X.N ω) (marks (X.B ω))) := by
  funext j
  simp only [slopeProfile, repin, Diagram.score, pinnedOf, scores]
  ring

lemma pinned_shift (t u : ℝ) (i : ℤ) (T : ScoreField) :
    repin (shift i (pinnedOf X t u T)) = pinnedOf X t u (shift i T) := by
  funext j
  simp only [repin, shift, pinnedOf, zero_add]
  ring

lemma repinShift_continuous (i : ℤ) : Continuous (fun P : Profile ℝ => repin (shift i P)) :=
  continuous_pi fun j => (continuous_apply _).sub (continuous_apply _)

/-- At every age the shifted pinned profile has the law of the pinned profile. -/
lemma avg_shift {G : Profile ℝ → ℝ} (hG : Measurable G) (u t : ℝ) (i : ℤ) :
    ∫ ω, G (repin (shift i (slopeProfile X u t ω))) ∂X.law =
      ∫ ω, G (slopeProfile X u t ω) ∂X.law := by
  have hL := (scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1 i
  have hI := (hL.comp (hG.comp (pinnedOf_measurable X t u))).integral_eq
  have e1 : (fun ω => G (repin (shift i (slopeProfile X u t ω)))) =
      (G ∘ pinnedOf X t u) ∘ (fun ω => shift i (scores (X.N ω) ((marks ∘ X.B) ω))) := by
    funext ω
    simp only [Function.comp_apply, slopeProfile_pinned, pinned_shift]
  have e2 : (fun ω => G (slopeProfile X u t ω)) =
      (G ∘ pinnedOf X t u) ∘ (fun ω => scores (X.N ω) ((marks ∘ X.B) ω)) := by
    funext ω
    simp only [Function.comp_apply, slopeProfile_pinned]
  rw [e1, e2]
  exact hI

/-- The first `HasLaw` of `SlopeInvariant`. -/
theorem slope_shift {u : ℝ} {ν : Measure (Profile ℝ)} (hl : SlopeLimit X u ν) (i : ℤ) :
    HasLaw (fun P => repin (shift i P)) ν ν := by
  haveI := hl.1
  have hR := repinShift_continuous i
  refine ⟨hR.measurable.aemeasurable, ?_⟩
  refine law_eq_of_cylinder fun G hG hb hj => ?_
  rw [integral_map hR.measurable.aemeasurable hG.aestronglyMeasurable]
  obtain ⟨T, -, -, h⟩ := hl.2.2
  obtain ⟨M, hM⟩ := hb
  obtain ⟨J, hJ⟩ := hj
  have hloc : ∃ J' : Finset ℤ, ∀ P Q, EqOn P Q (J' : Set ℤ) →
      G (repin (shift i P)) = G (repin (shift i Q)) := by
    refine ⟨insert i (J.image (· + i)), fun P Q hPQ => hJ _ _ fun j hj' => ?_⟩
    have h1 : j + i ∈ insert i (J.image (· + i)) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj')
    have h0 : 0 + i ∈ insert i (J.image (· + i)) := by
      rw [zero_add]; exact Finset.mem_insert_self _ _
    simp only [repin, shift]
    rw [hPQ (Finset.mem_coe.2 h1), hPQ (Finset.mem_coe.2 h0)]
  obtain ⟨-, hR'⟩ := h (fun P => G (repin (shift i P))) (hG.comp hR) ⟨M, fun P => hM _⟩ hloc
  obtain ⟨-, hG'⟩ := h G hG ⟨M, hM⟩ ⟨J, hJ⟩
  refine tendsto_nhds_unique hR' ?_
  refine hG'.congr fun n => ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact (avg_shift X hG.measurable u t i).symm

end TetrominoDeposition.Speed
