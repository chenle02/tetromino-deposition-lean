/- Le Chen. IV.3. Interpret a priced slab on the second sample. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FreeTarget
public import TetrominoDeposition.Shells.Diameter.WideProbe
public import TetrominoDeposition.Shells.Diameter.SplicePersist
public import TetrominoDeposition.Sh.Anchor.Lists

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

variable {Ω : Type u} {N : Ω → Counts} {T : Time} {A : Sources} {p : History}
  {b v s M : ℝ} {ω : Ω × Ω}

def sample (N : Ω → Counts) :=
  let f := Cell.stored N (fun _ => full)
  Prod.map f f

def layout (A : Sources) := Layout.free A.site

lemma sample_path (hT : s*M = (T:ℝ)) :
    slab (-(T:ℝ)) (s*M) (sample N ω) p ↔ path (N ω.2) (pre T) (post 0) p := by
  rw [slab,hT,neg_add_cancel,path,pre,post,NNReal.coe_zero,neg_zero]
  have he (t : ℝ) (ht : after t ≤ after 0) (z : Cell.Tag) :
      Launch (sample N ω) t z ↔ Launch (axis (N ω.2)) t z := by
    have hk : ¬ 0 < t := not_lt.mpr (Prod.Lex.monotone_fst _ _ ht)
    simp only [Launch,ite_eq_right hk]
    rfl
  exact ⟨fun hp => splice_persist hp fun t _ ht _ => he t ht _,
    fun hp => splice_persist hp fun t _ ht _ => (he t ht _).symm⟩

lemma sample_score (hT : s*M = (T:ℝ)) :
    Ramp.Scores (slab (-(T:ℝ)) (s*M) (sample N ω)) ((layout A).price A.offer) p v ↔
      path (N ω.2) (pre T) (post 0) p ∧ fromList A p v := by
  rw [Ramp.Scores,sample_path hT]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨z,hh,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Layout.price_iff.mp hh
    exact ⟨i,(show A.site i = p.start from hi).symm,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,Layout.price_iff.mpr ⟨i,hi.symm,rfl⟩,rfl⟩

lemma sample_contender (hT : s*M = (T:ℝ)) (hn : good (N ω.2)) :
    Ramp.Contender (slab (-(T:ℝ)) (s*M) (sample N ω)) ((layout A).price A.offer) b p ↔
      Near T A b (N ω.2) p := by
  have scores : {y | ∃ q, Ramp.Scores (slab (-(T:ℝ)) (s*M) (sample N ω))
      ((layout A).price A.offer) q y} = totals (N ω.2) A (pre T) (post 0) :=
    Set.ext fun _ => exists_congr fun _ => sample_score hT
  have hg : IsGreatest (totals (N ω.2) A (pre T) (post 0)) (Vacancy.maximum (N ω.2) T A) := by
    have ht : Span (pre T) (post 0) :=
      ⟨.inl rfl, .inr (.inl rfl), (pre_le_post T).trans (post_zero T), le_rfl⟩
    obtain ⟨x,hx⟩ := totals_max hn A ht
    rwa [Vacancy.maximum,hx.csSup_eq]
  unfold Ramp.Contender
  rw [scores]
  constructor
  · rintro ⟨x,y,hp,hm,hb⟩
    obtain ⟨hh,hf⟩ := (sample_score hT).mp hp
    exact ⟨hh,x,hf,sub_nonneg.mpr (hg.2 ⟨_,hh,hf⟩),by rwa [hm.unique hg] at hb⟩
  · rintro ⟨hp,x,hx,_,hu⟩
    exact ⟨x,_,(sample_score hT).mpr ⟨hp,hx⟩,hg,hu⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
