/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Depth bounds at a
fixed small scale, charging the nearer endpoint.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofDepth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Cell (EndFixed)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- The scale r is fixed before this estimate is used. This permits a
depth cutoff depending on r, including on bands of very short duration. -/
lemma either_layers (hw : World P f) (paths : UprightPaths.{u})
    (h : Dual.Standing S v) (hv : 0 ≤ v 0) {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀)
    {r : ℝ} (hr : S.t₀ ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ K e z y : ℝ, 1 ≤ K → 0 ≤ y →
      P.real {w | ¬ ∀ (a b : Layer) (q : History),
          IsLayer none a → IsLayer none b → e ≤ time a → time b ≤ e+K*r →
          q.Across (f w) none a b →
          (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
          P₀*|(q.displacement:ℝ)|/S.B r-C*(K+y)*S.B r-2*|v 0| * (K*r) ≤ cost (v 0) q} ≤
        C*Real.exp (-y) := by
  have hr0 := h.t₀_pos.trans_le hr
  have hB := h.B_pos hr0
  let W := D*S.B r^2
  have hW : 0 ≤ W := by positivity
  let A := 3*Real.exp 1*(r+1)+1
  have hA : 0 < A := by unfold A; positivity
  let C := max (2*(2*W+2)) ((P₀/S.B r+1)*A/S.B r)
  refine ⟨C,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro K e z y hK hy
  have hH : 0 < K*r := by positivity
  let T : Time := ⟨K*r+1, by positivity⟩
  let L := A*(K+y)
  obtain ⟨N,hn,hal⟩ := hw.window paths (e+K*r+1)
  let E (s : EndFixed) := {ω | ¬ ∀ i : ℤ, |(i:ℝ)-z| ≤ W*K → depth s T i (N ω) ≤ L}
  have hE (s : EndFixed) : P.real (E s) ≤ (2*W+2)*Real.exp (-y) :=
    depth_window paths hn s hK hr0 hW hy z
  refine le_trans (b := P.real (E .output ∪ E .input)) ?_ ?_
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hal,(paths.search.2 Ω P N hn).1] with ω hω hd hbad
    by_contra hgood
    refine hbad fun a b q _ _ ha hb hq hz => ?_
    have hs : ∃ s : EndFixed, |((s.pin q.finish q.start):ℝ)-z| ≤ W*K ∧ ω ∉ E s := by
      have eq : W*K = D*K*S.B r^2 := by unfold W; ring
      rw [eq]
      rcases hz with h₁ | h₂
      · exact ⟨.output,h₁,fun he => hgood (.inl he)⟩
      · exact ⟨.input,h₂,fun he => hgood (.inr he)⟩
    obtain ⟨s,hnear,hok⟩ := hs
    have hlen : depth s T (s.pin q.finish q.start) (N ω) ≤ L := by
      by_contra hh
      exact hok (fun hall => hh (hall _ hnear))
    obtain ⟨hq₁,hq₂⟩ := cover_path paths hω.1 hd.2 hH hω.2 ha hb hq s
    have hdur : 0 ≤ q.duration := sub_nonneg.mpr (time_mono hq.1.2.2.1)
    have hcost : -L ≤ cost (v 0) q := by
      rw [cost]
      linarith only [hq₁.trans hlen, mul_nonneg hv hdur]
    have hdisp := mul_le_mul_of_nonneg_left (hq₂.trans hlen) (div_nonneg hP hB.le)
    have hC : (P₀/S.B r+1)*A ≤ C*S.B r := (div_le_iff₀ hB).mp (le_max_right _ _)
    have hcal : (P₀/S.B r+1)*L ≤ C*(K+y)*S.B r := by
      unfold L
      rw [← mul_assoc, mul_right_comm C]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    rw [← div_mul_eq_mul_div]
    linarith only [hcal,hdisp,hcost,mul_nonneg (show 0 ≤ 2*|v 0| by positivity) hH.le]
  · calc _ ≤ P.real (E .output) + P.real (E .input) := measureReal_union_le _ _
      _ ≤ (2*W+2)*Real.exp (-y) + (2*W+2)*Real.exp (-y) := add_le_add (hE _) (hE _)
      _ = 2*(2*W+2)*Real.exp (-y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end TetrominoDeposition.Sh.Upright.Slab
