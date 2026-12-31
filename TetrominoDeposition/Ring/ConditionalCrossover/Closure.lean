/-
Le Chen. Conditional crossover from the common scale and line inputs. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalCrossover.Clocks
public import TetrominoDeposition.Ring.ConditionalCrossover.Speeds
public import TetrominoDeposition.Ring.LinePowers.Closure
public import TetrominoDeposition.Ring.Substitution.Proof

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical ConditionalCrossover

theorem conditionalCrossover.{u} : ConditionalCrossover.{u} := by
  intro α _ B scales line
  obtain ⟨witness,L₀,s₇,k,K,hL₀,hs₇,hk,hK,pos,mono,atWidth⟩ := scales
  obtain ⟨s₈,a,A,hs₈,ha,hA,powers⟩ := (linePowers.{u} α B line).2
  obtain ⟨L₁,c,C,hL₁,hc,lo,hi,convert⟩ := substitution.{u} B L₀ s₇ s₈ k K a A
    hL₀ hs₇ hk hK pos mono hs₈ ha hA (fun t ht => (powers t ht).1)
  refine ⟨witness,L₁,max s₇ s₈,c,C,hL₀.trans hL₁,le_max_of_le_left hs₇,hc,
    (lo.trans hK).trans hi,?_⟩
  intro L _ hl μ l γ small large
  obtain ⟨T,σ₂,hT,matchT,_,speeds,stat,rateP,rateF,obs⟩ := atWidth L (hL₁.trans hl)
  obtain ⟨cut,atMatch⟩ := convert L hl
  obtain ⟨start,orderT,gaps,timeRate,launchRate,tab⟩ := atMatch T hT matchT
  have sp := speed_bounds (l := l) (T := T) (x := large - small) (y := small)
    (c := c) (C := C) witness (by
      intro S _ P _ N M hm
      obtain ⟨_,eq,left,mid,right⟩ := speeds S P N M hm
      exact ⟨eq,(gaps _ eq).2 _ _ left mid right⟩)
  obtain ⟨π,st,ts,integrable,width⟩ := stat
  exact ⟨cut,T,σ₂,start,orderT,sp.1,sp.2,
    ⟨π,st,ts,integrable,LinePowers.widen (Nat.cast_nonneg L) width lo hi⟩,
    timeRate _ rateP,launchRate _ rateF,both_clocks (le_max_left _ _) tab obs⟩

end TetrominoDeposition.Ring
