/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. The normalized scale, the
physical clock and the strict ratio. The last contradiction follows
Cell.PhysicalStrictDrop.Closure.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofLimit
public import TetrominoDeposition.Sh.UprightRatiosProofLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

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

end TetrominoDeposition.Sh.Upright.Ratios

namespace TetrominoDeposition.Sh

/-- P:sh-bar-count II. The U2 route conversion handles stays and moves
directly, so the I10a premise can be left unused. -/
theorem uprightRatios.{u} : UprightRatios.{u} := by
  intro _paths g B hs hf hB ht hp
  have hd := Upright.Ratios.unscale_drop (Upright.Ratios.drop (Upright.Ratios.supply hs hf hB ht hp))
  exact ⟨hd,Upright.Ratios.consequence hB hp hd⟩

end TetrominoDeposition.Sh
