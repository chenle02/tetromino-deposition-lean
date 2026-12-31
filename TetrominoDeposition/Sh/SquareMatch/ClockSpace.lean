/-
Le Chen. The two independent halves of the square clock space and its operations.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SquareMatchTarget
public import TetrominoDeposition.Exchange.Radii.Reads
import TetrominoDeposition.Exchange.Radii.Setup
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.SquareMatch

open Graphical Exchange Shells.HistoryJoin

/-- The square reads only the true stream. This map is measurable on the
whole space, including the exceptional axes with a nonzero false stream. -/
lemma counts_measurable : Measurable Swap.counts :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_of_countable Int.toNat).comp
      ((read_at (i,true) t).comp (measurable_snd.comp measurable_subtypeVal))

/-- At fraction one the square reader gives the original counts almost
surely. Replacing both readers preserves the product law of the two halves. -/
lemma fullReads {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads 1 μ N B) :
    Reads 1 μ Swap.counts (fun _ => full) := by
  have hb : B =ᵐ[μ] fun _ => full := by
    filter_upwards [(Cell.endpoints R.clocks).2 rfl] with x hx
    exact funext hx
  have hn : N =ᵐ[μ] Swap.counts := by
    filter_upwards [R.half,hb] with x hx ex
    change x.1.2 = Cell.storeField (Cell.fieldOf (N x) (B x)) at hx
    funext i t
    rw [Swap.counts,hx,ex]
    simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits,full]
  have he : (fun x => (N x,B x)) =ᵐ[μ] fun x => (Swap.counts x,full) := by
    filter_upwards [hn,hb] with x h k
    exact Prod.ext h k
  have hs : Cell.stored N B =ᵐ[μ] Cell.stored Swap.counts (fun _ => full) := by
    filter_upwards [hn,hb] with x h k
    change Cell.storeField (Cell.fieldOf (N x) (B x)) =
      Cell.storeField (Cell.fieldOf (Swap.counts x) full)
    rw [h,k]
  refine ⟨marked_law R.clocks counts_measurable measurable_const ?_ ?_,?_,?_⟩
  · filter_upwards [R.clocks.1.2.1,hn] with x hx ex
    exact ex ▸ hx
  · exact IdentDistrib.of_ae_eq (R.clocks.1.1.prodMk R.clocks.2.1).aemeasurable he
  · rw [R.law,Measure.map_congr hs]
  · filter_upwards [R.half,hs] with x h k
    exact h.trans k

/-- A single two-sided law, with the swap and refill chosen at each
horizon before the probability law of the cuts. -/
theorem clockSpace : ClockSpace := by
  obtain ⟨μ,hμ,N,B,h⟩ := Radii.readsSupply 1 zero_lt_one
  have R := fullReads h
  obtain ⟨C,hC,hm,hops⟩ := Radii.operations_at R
  choose G swap fill hw using hops
  refine ⟨⟨μ,C,hC,swap,fill⟩,hμ,R.clocks.1,R.law,hm,fun T => ⟨G T,(hw T).1,?_⟩⟩
  intro τ hτ
  exact (hw T).2 τ

end TetrominoDeposition.Sh.SquareMatch
