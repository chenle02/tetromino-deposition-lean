/-
Le Chen. Equivalence of the decreasing local test and the exact confined path bound. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Read
public import TetrominoDeposition.Ring.Confined.Search

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Shortfall Confined Returns

/-- Stays used to fill the gaps between requested launches can improve
the reward but leave the visited set unchanged. Conversely the actual
steps of a violating path give a request with the same reward. -/
lemma localTest_iff {L : ℕ} [NeZero L] {s t : Time} {J : Set ℤ} {n : Counts}
    (hn : regular n) (m : Cell.Bits) (hst : s ≤ t)
    (hj : InjOn (fun x : ℤ => (x : ZMod L)) J) (z : ℤ) (e : ℝ) :
    Cell.region (projected L J s t) (Cell.fieldOf n m) ∈ localTest L s t z J e ↔
      ∀ (y q : ℤ) (V : Set ℤ), V ⊆ J →
        traceRing (sliceWord L n m s t) z y q V → (q:ℝ) ≤ e := by
  obtain ⟨σ,he⟩ := extend_rep hj
  have hr := reCounts_regular σ hn
  have same (x : ℤ) (hx : x ∈ J) : SameSite L n m (reCounts σ n) (reBits σ m) x := by
    simp only [SameSite,reCounts,reBits,comp_apply,he x hx,and_self,implies_true]
  have tr (y q : ℤ) (V : Set ℤ) (hv : V ⊆ J) :
      traceRing (sliceWord L n m s t) z y q V ↔
        traceLine (reCounts σ n) (reBits σ m) s (Ioc s t) z y q V :=
    match_traces hn hr fun x hx => same x (hv hx)
  constructor
  · intro h y q V hv path
    obtain ⟨cs,hp,rfl⟩ := (tr y q V hv).mp path
    obtain ⟨a,ha,req⟩ := request_of_route hr hp Ioc_subset_Ioi_self
    have ht : a ≤ t := ha.elim (fun h => h.le.trans hst) (fun h => h.2)
    exact le_of_not_gt fun hq => h ⟨q,cs,hv,hq,(asks_iff he hv le_rfl).mpr (req t ht)⟩
  · rintro h ⟨q,cs,hv,hq,ha⟩
    obtain ⟨y,r,hle,path⟩ := realize hr hst ((asks_iff he hv le_rfl).mp ha)
    have hw := h y r _ hv ((tr y r _ hv).mpr path)
    exact hq.not_ge ((Int.cast_le.mpr hle).trans hw)

end TetrominoDeposition.Ring.Intervals
