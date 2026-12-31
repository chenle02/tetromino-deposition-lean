/-
Le Chen. The common measurable failure event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylScore
public import TetrominoDeposition.Shells.Interior.CylLook

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {a T y W w b h l : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ}
  {r : Fin m → ℝ} {X : AxisZ}

lemma cyl_fail_iff (hX : RegularAxis X) (hl : 0 < l) :
    Fail a T y W w b h l e r X ↔
      ∃ z : ℝ, Maximum (Confined a T y W X) (Pairs e r) ↑z ∧
      ∃ p s, Scores (Confined a T y W X) (Pairs e r) p s ∧
        z-s ≤ b ∧ Probed (before a) (after (a+T)) (siteWindow y w) X p ∧
      ∃ q u, Scores (Confined a T y W X) (Pairs e r) q u ∧
        z-u ≤ b ∧ Probed (before a) (after (a+T)) (siteWindow y w) X q ∧
        ¬ (cylClose a T h X p q ∧ cylOften a T l X p q) := by
  constructor
  · rintro ⟨p,q,⟨⟨_,⟨z,s,hm,hp,rfl⟩,hb⟩,hc⟩,⟨hq,hq'⟩,hf⟩
    obtain ⟨u,hu,hb'⟩ := (contender_at hm).mp hq
    rw [cyl_close_iff hX hp.1.1 hu.1.1,cyl_often_iff hX hp.1.1 hu.1.1 hl] at hf
    exact ⟨z,hm,p,s,hp,hb,(cyl_confines_iff hX hp.1.1).mp hc,
      q,u,hu,hb',(cyl_confines_iff hX hu.1.1).mp hq',hf⟩
  rintro ⟨z,hm,p,s,hp,hb,hc,q,u,hu,hb',hq',hf⟩
  rw [← cyl_close_iff hX hp.1.1 hu.1.1,← cyl_often_iff hX hp.1.1 hu.1.1 hl] at hf
  exact ⟨p,q,⟨(contender_at hm).mpr ⟨s,hp,hb⟩,(cyl_confines_iff hX hp.1.1).mpr hc⟩,
    ⟨(contender_at hm).mpr ⟨u,hu,hb'⟩,(cyl_confines_iff hX hu.1.1).mpr hq'⟩,hf⟩

lemma cyl_visible_fail (hl : 0 < l) :
    Visible Prod.snd (fun z : (Fin m → ℝ) × AxisZ => Fail a T y W w b h l e z.1 z.2) := by
  refine Visible.congr ?_ (fun z hx =>
    (cyl_fail_iff (a := a) (T := T) (y := y) (W := W) (w := w) (b := b) (h := h)
      (e := e) (r := z.1) hx hl).symm)
  refine cyl_max measurable_snd measurable_fst fun z hz => ?_
  refine cyl_scored measurable_snd measurable_fst fun p s hp hs =>
    Visible.and (Visible.of_meas (measurableSet_le (hz.sub hs) measurable_const))
      (Visible.and (cyl_probed measurable_snd hp _ _ _) ?_)
  refine cyl_scored measurable_snd measurable_fst fun q u hq hu =>
    Visible.and (Visible.of_meas (measurableSet_le (hz.sub hu) measurable_const))
      (Visible.and (cyl_probed measurable_snd hq _ _ _) (Visible.neg ?_))
  exact (look_close measurable_snd hp hq).and (look_often measurable_snd hp hq)

end TetrominoDeposition.Shells.Interior
