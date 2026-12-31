/-
Le Chen. Unit (iii) AffineTails: `passage` cut and leg facts used for window
concatenation and connecting sites, from proved library theorems
(`passageComposition`, `connection_bound`, `route_bounds`).
-/
module

public import TetrominoDeposition.Speed.AffineTails.WindowLaw
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.ConnectionBound
public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

lemma throughCut_of_good {n : Counts} {b : Marks} (hn : good n) {s t r : Time}
    (hst : s ≤ t) (x y : ℤ) (hr : r ∈ Set.Icc s t) : ThroughCut n b s r t x y := by
  obtain ⟨_, _, hUn⟩ := passageComposition
  have hS := (hUn n hn b).2 s t hst y
  obtain ⟨hA, hB, hC, hD, hE⟩ := hS
  obtain ⟨p1, p2, p3, p4⟩ := hC x
  exact p4 r hr

/-- Existence of a cut site achieving the `passage` value at any intermediate time. -/
lemma exists_cut_site {n : Counts} {b : Marks} (hn : good n) {s r t : Time}
    (hsr : s ≤ r) (hrt : r ≤ t) (x y : ℤ) :
    ∃ z : ℤ, passage n b s r x z + passage n b r t z y = passage n b s t x y := by
  have hcut := throughCut_of_good (b := b) hn (hsr.trans hrt) x y ⟨hsr, hrt⟩
  obtain ⟨z, hz⟩ := Set.mem_range.mp hcut.2.1
  exact ⟨z, hz⟩

/-- Every intermediate site's two-piece value is bounded by the whole value. -/
lemma cut_sum_le_passage {n : Counts} {b : Marks} (hn : good n) {s r t : Time}
    (hsr : s ≤ r) (hrt : r ≤ t) (x y z : ℤ) :
    passage n b s r x z + passage n b r t z y ≤ passage n b s t x y := by
  have hcut := throughCut_of_good (b := b) hn (hsr.trans hrt) x y ⟨hsr, hrt⟩
  exact hcut.2.2 (Set.mem_range_self z)

lemma leg_to_winAffineScore_le {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u ν θ : ℝ) {x y : ℤ} {a s : Time}
    (has : a ≤ s) (pval : ℝ) (ω : S) (hn : good (N ω)) (he : exactDepth (N ω))
    (hleg : leg (N ω) (marks (B ω)) a s x y (u + θ) pval) :
    pval - ((s : ℝ) - (a : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) ≤
      winAffineScore P N B u ν θ y ⟨(a, s), has⟩ ω := by
  have hls' : pval ≤ lineScore (N ω) (marks (B ω)) y ⟨(a, s), has⟩ .output (u + θ) :=
    leg.to_output (v := (⟨(a, s), has⟩ : Window)) (u := u + θ) hleg hn he
  unfold winAffineScore
  simp only at hls' ⊢
  linarith

/-- Connection bound for the physical bit marks: nonnegative-weight connection
exists with failure probability at most `exp (|x - y| - d m)`. -/
lemma connectionBound_bits {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) :
    ∃ d : ℝ, 0 < d ∧ ∀ (a : Time) (m : ℕ) (x y : ℤ),
      P.real {ω | passage (N ω) (marks (B ω)) a (a + (m : Time)) x y < (0 : WithBot ℤ)} ≤
        Real.exp (|((x - y : ℤ) : ℝ)| - d * (m : ℝ)) := by
  have hc := connection_bound (cell_inputs h) (cell_interacts hα)
  unfold ConnectionBound at hc
  obtain ⟨d, hd, hall⟩ := hc
  refine ⟨d, hd, ?_⟩
  intro a m x y
  simpa [Function.comp_def] using hall a m x y

end AffineTails
end TetrominoDeposition.Speed
