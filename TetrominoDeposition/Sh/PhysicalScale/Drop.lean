/-
Le Chen. T:sh-order, II. The strict drop for the squared inverse divided by time. Adapted
from Sh.UprightRatiosProof. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Limit
public import TetrominoDeposition.Sh.PhysicalScale.Loss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

/-- Failure of a strict drop would force the large-time speed below
its own secant. A single realization of the rate-one clock law suffices
here since the estimates hold on every such space. -/
lemma drop.{u} {v B : ℝ → ℝ} (data : Data.{u} v B) : Cell.StrictDrop B := by
  by_contra hno
  obtain ⟨t,ζ,p,l,θ,δ,r,G,ht,hz,hp,hl,hθ,hr,hr',heq,hg,loss⟩ := Drop.select_age data hno
  obtain ⟨Ω,_,P,_,N,_,hm⟩ := Cell.bits_exist.{u} 1
  have hv := data.speed Ω P N hm.1
  have hb := data.scale.1 t ht
  have hi := Drop.speed_bound hm.1 hv hg (loss Ω P N hm.1) ht hb hz hl hθ hr heq
  have lo := Cell.PhysicalStrictDrop.speed_lower data.convex ht hb (data.scale.2.2.2.2.1 t ht) hp
  exact (Real.log_neg hr hr').not_ge ((mul_nonneg hθ.le lo).trans hi)

end TetrominoDeposition.Sh.PhysicalScale
