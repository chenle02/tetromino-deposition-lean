/-
Le Chen. Reading scores and the constrained maximum. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ}
  {a T y W : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ} {r : Ω → Fin m → ℝ}

lemma cyl_scored (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p u, Observed Y p → Measurable u → Visible Y (fun w => E w (p w) (u w))) :
    Visible Y (fun w => ∃ p u, Scores (Confined a T y W (Y w)) (Pairs e (r w)) p u ∧
      E w p u) := by
  have hh : Visible Y (fun w => ∃ p, InBand (before a) (after (a+T))
      (siteWindow y W) (Y w) p ∧ ∃ i, e i = (p.start,p.finish) ∧
        E w p (r w i + p.reward)) := by
    refine cyl_visible hY fun p hp => Visible.ex fun i =>
      Visible.and (Visible.of_meas (measurableSet_eq_fun measurable_const
        (hp.start.prodMk hp.finish))) (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.reward
  refine hh.congr fun _ _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,⟨hp,_,⟨i,hi,rfl⟩,rfl⟩,he⟩
  rintro ⟨p,_,⟨hp,_,⟨i,hi,rfl⟩,rfl⟩,he⟩
  exact ⟨p,hp,i,hi,he⟩

lemma cyl_max (hY : Measurable Y) (hr : Measurable r) {E : Ω → ℝ → Prop}
    (h : ∀ u, Measurable u → Visible Y (fun w => E w (u w))) :
    Visible Y (fun w => ∃ u : ℝ, Maximum (Confined a T y W (Y w)) (Pairs e (r w)) ↑u ∧
      E w u) := by
  have H : Visible Y (fun w => ∃ p s, Scores (Confined a T y W (Y w)) (Pairs e (r w)) p s ∧
      (¬ ∃ q t, Scores (Confined a T y W (Y w)) (Pairs e (r w)) q t ∧ s < t) ∧ E w s) := by
    refine cyl_scored hY hr fun _ s _ hs => Visible.and (Visible.neg ?_) (h s hs)
    exact cyl_scored hY hr fun _ _ _ ht => Visible.of_meas (measurableSet_lt hs ht)
  refine H.congr fun _ _ => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hn,he⟩
    exact ⟨s,maximum_iff.mpr ⟨⟨p,hp⟩,fun q t hq =>
      le_of_not_gt fun h' => hn ⟨q,t,hq,h'⟩⟩,he⟩
  rintro ⟨s,hm,he⟩
  obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp hm
  exact ⟨p,s,hp,fun ⟨q,t,hq,ht⟩ => ht.not_ge (hh _ _ hq),he⟩

end TetrominoDeposition.Shells.Interior
