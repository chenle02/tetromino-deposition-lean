/-
Le Chen. P:sh-chord A4a. Clipping for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/KeepChildAverage, KeepSections, FixedUnderRefresh, SaturateScore, CenteredChild,
CenteringCost.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Counting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (section_congr trimScore trim_bound trim_shrink trim_meas)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

section KeepChildAverage

variable (hc : Inputs μ ρ frames labels)

lemma keep_sub (t h l d : Time) (X Y : FilmL ρ) :
    keepOne hc t h l d (X-Y) = keepOne hc t h l d X-keepOne hc t h l d Y := by
  simp only [keepOne,proj_sub]

lemma keep_child (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (projectPiece hc (t+h) l X) =
      projectPiece hc t (h+l+d) X := by
  rw [keepOne,proj_adjacent_rev,proj_adjacent,add_assoc h l d]

lemma child_keep (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h) l (keepOne hc t h l d X) =
      projectPiece hc t (h+l+d) X := by
  rw [keepOne,proj_adjacent_rev,add_assoc t h l,proj_adjacent]

lemma keep_effect (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (oneEffect hc t h l d X) = oneEffect hc t h l d X := by
  rw [oneEffect,keep_sub,keep_twice,keep_parent]

lemma child_parent (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h) l (projectPiece hc t (h+l+d) X) =
      projectPiece hc t (h+l+d) X := by
  have he := child_keep hc t h l d (projectPiece hc t (h+l+d) X)
  rwa [keep_parent,proj_idem] at he

lemma parent_keep (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t (h+l+d) (keepOne hc t h l d X) =
      projectPiece hc t (h+l+d) X := by
  have he := child_keep hc t h l d (keepOne hc t h l d X)
  rw [keep_twice,child_keep] at he
  exact he.symm

end KeepChildAverage

section KeepSections

variable (hc : Inputs μ ρ frames labels)

lemma parent_effect (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t (h+l+d) (oneEffect hc t h l d X) = 0 := by
  rw [oneEffect,proj_sub,parent_keep,proj_idem,sub_self]

lemma keep_before (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t h (keepOne hc t h l d X) = keepOne hc t h l d X := by
  rw [keepOne,proj_idem]

lemma keep_after (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h+l) d (keepOne hc t h l d X) = keepOne hc t h l d X := by
  rw [keepOne,← proj_comm hc (le_self_add : t+h ≤ t+h+l),proj_idem]

lemma proj_enclosed (ht : t ≤ u) (hu : u+l ≤ t+s) (X : FilmL ρ) :
    projectPiece hc u l (projectPiece hc t s X) = projectPiece hc t s X := by
  obtain ⟨h,rfl⟩ := exists_add_of_le ht
  obtain ⟨d,hd⟩ := exists_add_of_le hu
  rw [add_assoc t h l,add_assoc t (h+l) d] at hd
  rw [add_left_cancel hd,child_parent]

lemma fixed_enclosed (ht : t ≤ u) (hu : u+l ≤ t+s) {X : FilmL ρ}
    (hx : projectPiece hc t s X = X) : projectPiece hc u l X = X := by
  have he := proj_enclosed hc ht hu X
  rwa [hx] at he

end KeepSections

section FixedUnderRefresh

variable (hc : Inputs μ ρ frames labels)

lemma refresh_fixed {X : FilmL ρ} (hx : projectPiece hc t s X = X) :
    ∀ᵐ p : Film × Film ∂ρ.prod ρ, X (alternate t s p) = X p.1 := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film =>
      (X p.1-X (alternate t s p))^2) (ρ.prod ρ) :=
    (((Lp.memLp X).comp_measurePreserving hf).sub
      (alternate_mem hc t s (Lp.memLp X))).integrable_sq
  have h := double_loss hc t s X
  simp [pieceLoss,hx] at h
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) hi).mp h
  filter_upwards [he] with p hp
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hp)).symm

lemma fixed_comp {X Y : FilmL ρ} (hx : projectPiece hc t s X = X)
    {φ : ℝ → ℝ} (hy : ⇑Y =ᵐ[ρ] φ ∘ ⇑X) : projectPiece hc t s Y = Y := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h : ⇑Y ∘ alternate t s =ᵐ[ρ.prod ρ] ⇑Y ∘ Prod.fst := by
    filter_upwards [refresh_fixed hc hx,hf.quasiMeasurePreserving.ae hy,
      (refresh_mp hc t s).quasiMeasurePreserving.ae hy] with p hp ha hb
    exact hb.trans ((congrArg φ hp).trans ha.symm)
  apply Lp.ext
  refine (proj_ae hc t s Y).trans ((section_congr h).trans ?_)
  exact Eventually.of_forall fun f => by simp

end FixedUnderRefresh

section SaturateScore

lemma trim_two (B : ℝ) (X : FilmL ρ) : MemLp (trimScore B ∘ ⇑X) 2 ρ := by
  refine MemLp.of_bound ?_ |B| ?_
  · exact ((trim_meas B).comp_aemeasurable (Lp.memLp X).aemeasurable).aestronglyMeasurable
  exact Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact trim_bound _ _

def trimL (B : ℝ) (X : FilmL ρ) : FilmL ρ := (trim_two B X).toLp _

lemma trim_ae (B : ℝ) (X : FilmL ρ) :
    ⇑(trimL B X) =ᵐ[ρ] trimScore B ∘ ⇑X := MemLp.coeFn_toLp _

lemma trim_contract (hb : 0 ≤ B) (X : FilmL ρ) : ‖trimL B X‖^2 ≤ ‖X‖^2 := by
  rw [film_square,film_square]
  refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
  filter_upwards [trim_ae B X] with f hf
  rw [hf]
  exact sq_le_sq.mpr (trim_shrink hb _)

end SaturateScore

section CenteredChild

variable (hc : Inputs μ ρ frames labels)

def centeredChild (hc : Inputs μ ρ frames labels) (t h l d : Time) (B : ℝ)
    (X : FilmL ρ) : FilmL ρ :=
  let V := trimL B (oneEffect hc t h l d X)
  V - projectPiece hc t (h+l+d) V

lemma keep_trim {X : FilmL ρ} (hx : keepOne hc t h l d X = X) (B : ℝ) :
    keepOne hc t h l d (trimL B X) = trimL B X := by
  have h₁ := keep_before hc t h l d X
  have h₂ := keep_after hc t h l d X
  rw [hx] at h₁ h₂
  rw [keepOne,fixed_comp hc h₂ (trim_ae B X),fixed_comp hc h₁ (trim_ae B X)]

lemma keep_centered (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    keepOne hc t h l d (centeredChild hc t h l d B X) =
      centeredChild hc t h l d B X := by
  simp only [centeredChild,keep_sub,keep_parent,keep_trim hc (keep_effect hc t h l d X)]

lemma centered_zero (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    projectPiece hc (t+h) l (centeredChild hc t h l d B X) = 0 := by
  have he := child_keep hc t h l d (centeredChild hc t h l d B X)
  rw [keep_centered] at he
  rw [he]
  simp only [centeredChild,proj_sub,proj_idem,sub_self]

lemma centered_small (t h l d : Time) (hb : 0 ≤ B) (X : FilmL ρ) :
    ‖centeredChild hc t h l d B X‖^2 ≤ ‖oneEffect hc t h l d X‖^2 := by
  have he := proj_pythagoras hc t (h+l+d) (trimL B (oneEffect hc t h l d X))
  exact (le_of_add_le_of_nonneg_left he.le (sq_nonneg _)).trans (trim_contract hb _)

end CenteredChild

section CenteringCost

variable (hc : Inputs μ ρ frames labels)

lemma centered_cost (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    let U := oneEffect hc t h l d X
    ‖U-centeredChild hc t h l d B X‖^2 ≤ ‖U-trimL B U‖^2 := by
  intro U
  have he : U-centeredChild hc t h l d B X =
      U-trimL B U-projectPiece hc t (h+l+d) (U-trimL B U) := by
    unfold U
    simp only [centeredChild,proj_sub,parent_effect]
    abel
  rw [he]
  exact le_of_add_le_of_nonneg_left (proj_pythagoras hc t (h+l+d) _).le (sq_nonneg _)

lemma effect_cost (t h l d : Time) (X : FilmL ρ) :
    ‖oneEffect hc t h l d X‖^2 ≤ pieceLoss hc (t+h) l X := by
  have he := proj_contract hc t h (projectPiece hc (t+h+l) d (X-projectPiece hc (t+h) l X))
  change ‖keepOne hc t h l d (X-projectPiece hc (t+h) l X)‖^2 ≤ _ at he
  rw [keep_sub,keep_child] at he
  exact he.trans (proj_contract hc (t+h+l) d (X-projectPiece hc (t+h) l X))

lemma effect_test {Y : FilmL ρ} (hy : keepOne hc t h l d Y = Y) (X : FilmL ρ) :
    inner ℝ Y (oneEffect hc t h l d X) =
      inner ℝ Y X-inner ℝ Y (projectPiece hc (t+h) l X) := by
  rw [oneEffect,← keep_child,inner_sub_right,← keep_symm,← keep_symm,hy]

end CenteringCost

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
