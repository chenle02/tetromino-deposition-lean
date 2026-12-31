module

public import TetrominoDeposition.Ordered.Cancellation

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
  {P : Measure Ω} {ν : Measure F} {w : Weights Ω} {r s : Radius Ω F}

/-- Conditional cancellation at a fixed pair of cuts, for any deterministic
ordered list satisfying the fixed-radius and pairwise laws. -/
theorem conditionalExchange : ConditionalExchange := by
  intro Ω F _ _ P ν _ _ w rs h hn hw hd hm
  refine ⟨?_, hn.imp (fun hs => hs.good_swap ν), stopped_meas h,
    first_exchange h hn, exchange_twice h hn, exchange_law h hn, exchange_weights h,
    cancel_stopped h hn, failure_bound (stopped_meas h) hw hd hm (cancel_stopped h hn)⟩
  intro r hr
  exact ⟨(h r hr).good_meas, (h r hr).good_swap, (h r hr).good_joint⟩

end TetrominoDeposition.Ordered
