/-
Le Chen. Joint replay respects all layers, including extra stays in either clock record.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertReplay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

variable {a b v d r w : ℝ} {p q : History} {X Y Z : AxisZ} {f : ℝ → ℝ} {J : Set ℤ}

lemma replay_relation {R : ℤ → ℤ → Prop} {S : Set ℝ} (hp : Loose X a b p)
    (hq : Loose X a b q) (hf : Placed p Y a b f) (hg : Placed q Z a b f)
    (h₁ : certTimes p ⊆ S) (h₂ : certTimes q ⊆ S) (ho : StrictMonoOn f S)
    (hr : SiteTest R a p q) : SiteTest R a (replay f p) (replay f q) := by
  have hs (t : ℝ) (ht : t ∈ S) (ha : a ≤ t) :
      R ((replay f p).site (after (f t))) ((replay f q).site (after (f t))) := by
    rw [replay_after hp (fun _ h => ho.le_iff_le (h₁ h) ht),
      replay_after hq (fun _ h => ho.le_iff_le (h₂ h) ht)]
    exact hr.at_layer ((Selected.before_mono ha).trans (Diameter.splice_before_lt_after _).le)
  refine ⟨?_,?_,?_⟩
  · rw [hp.replay_first hf,hq.replay_first hg]
    exact hr.1
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact hs _ (h₁ (certTimes_mem he)) (hp.action _ he).2.2.1.1
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact hs _ (h₂ (certTimes_mem he)) (hq.action _ he).2.2.1.1

lemma replay_box (hp : BoxCrossing v a b d J X p)
    (hy : RegularAxis Y) (hab : a < b) (hf : Placed p Y a b f)
    (ho : StrictMonoOn f (certTimes p)) : ∃ u, BoxCrossing v a b d J Y u := by
  obtain ⟨u,hu,_,he⟩ := replay_crossing hp.1 hy hab hf ho
  have ht : SiteTest (fun x _ => x ∈ J) a p p :=
    (siteTest_iff hp.1.1 hp.1.1 _).mpr (fun c hc _ => hp.2 c hc)
  have hl := loose_of_across hp.1.1
  have hs := replay_relation hl hl hf hf Subset.rfl Subset.rfl ho ht
  refine ⟨u,hu,fun c hc => ?_⟩
  rw [he]
  exact hs.at_layer ((crossing_on hu.1).mp hc).2.1

lemma replay_pair (hs : Spaced v a b r d w X X p q)
    (hy : RegularAxis Y) (hz : RegularAxis Z) (hab : a < b)
    (hf : Placed p Y a b f) (hg : Placed q Z a b f)
    (ho : StrictMonoOn f (certTimes p ∪ certTimes q)) :
    ∃ u s, Spaced v a b r d w Y Z u s := by
  obtain ⟨hp,hpr,hq,hqr,hc⟩ := hs
  obtain ⟨u,hu,hs,he⟩ := replay_crossing hp hy hab hf (ho.mono subset_union_left)
  obtain ⟨s,hw,hs',he'⟩ := replay_crossing hq hz hab hg (ho.mono subset_union_right)
  have ht : SiteTest (fun x y => |(x:ℝ)-y| ≤ w) a p q :=
    (siteTest_iff hp.1 hq.1 _).mpr hc
  have hr := replay_relation (loose_of_across hp.1) (loose_of_across hq.1)
    hf hg subset_union_left subset_union_right ho ht
  refine ⟨u,s,hu,hs.symm ▸ hpr,hw,hs'.symm ▸ hqr,fun c hcu _ => ?_⟩
  rw [he,he']
  exact hr.at_layer ((crossing_on hu.1).mp hcu).2.1

end TetrominoDeposition.Shells.Interior
