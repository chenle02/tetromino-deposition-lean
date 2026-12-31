/- Le Chen. T:line-variance (c). Box and line forms of L:jar-repeat. Book, Chapter 13. -/
module

public import TetrominoDeposition.EveryJar.RepeatAward

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

universe u

namespace Repeat

theorem repeat_box (reward : JarReward) (rule : JarParentRule) (paths : JarParentPaths)
    (split : JarSplit) (decisions : JarDecisions) : JarRepeatBox := by
  intro Λ T X hx δ x
  dsimp only [jarProposal]
  intro t ht y
  have hj := (readBox_spec hx Λ 0 T _).mpr rfl
  have he := extends_mask split decisions hx hj δ x
  exact ⟨fun f => compare rule paths he f t y,fun hs hz hin =>
    gain reward rule paths (accepts_mask rule paths split decisions hx hj δ x hs) ht hz hin⟩

theorem repeat_line (box : JarRepeatBox) (removal : JarBoxRemoval.{u}) : JarRepeatLine.{u} := by
  intro Ω _ P _ N hn
  filter_upwards [(depth_and_good hn).2,removal Ω P N hn] with ω ho hr
  intro T b δ x
  dsimp only
  intro t ht y
  obtain ⟨m,hm⟩ := hr T
  let X : JarHistory := (N ω,b)
  let O := (jarProposal X x).1.1
  let l := (jarSelected O.1 O.2 true t y).1
  let Λ := Finset.Icc (-(m : ℤ)) m ∪ l.toFinset.image (fun z => z.1.1)
  have inside : ∀ z ∈ l, z.1.1 ∈ Λ := fun z hz =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz))
  have h := box Λ T X ho δ x t ht y
  obtain ⟨hc,hs⟩ := hm Λ Finset.subset_union_left b δ x
  dsimp only [X] at h
  rw [hc,hs] at h
  exact ⟨h.1,fun stop mark => h.2 stop mark inside⟩

end Repeat

theorem jarRepeatsSupply : JarRepeatsSupply.{u} := by
  intro reward rule paths split decisions removal
  have box := Repeat.repeat_box reward rule paths split decisions
  exact ⟨Repeat.repeat_readers paths,box,Repeat.repeat_line box removal⟩

end TetrominoDeposition.EveryJar
