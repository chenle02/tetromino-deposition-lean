/-
Le Chen. P:sh-chord A4c. Iterate the division estimate on the marked film law. Book, Chapters
14 and 20. Adapted from Cell/StripChoicesClosure, StripIterationRecursion and
StripIterationFilm.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Energy

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

/-- A lower variance at the selected level cannot persist through 100H
refinements with the prescribed losses. -/
lemma impossible {H : ℕ} {D C π S z : ℝ} {E : ℕ → ℝ}
    (hc : 1 ≤ C) (hs : 0 < S) (hπ : 0 < π) :
    let A := base H
    let q := momentOrder H
    0 < q → 200*q^2*A^4*(C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ))) < 1 →
    S/(10*A^2) ≤ z → π*z^2/(2*q^2) ≤ E 0 →
    E (100*H) ≤ 4*D*A^4*π*S^2 →
    (∀ d < 100*H, 2*E d ≤ E (d+1)+C*A^(-(10:ℝ))*π*S^2) → False := by
  intro A q hq hsmall hz hv ht hd
  let Y := π*S^2
  have hY : 0 < Y := mul_pos hπ (pow_pos hs _)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have h₀ := StripIteration.lower hs hA hq hπ hz hv
  have hupp := StripIteration.iterate H E D C Y (zero_le_one.trans hc) hY.le
    (by rw [show Y = π*S^2 from rfl,← mul_assoc _ π]; exact ht)
    (fun d h => by rw [show Y = π*S^2 from rfl,← mul_assoc _ π]; exact hd d h)
  apply lt_irrefl Y
  calc
    Y ≤ 200*q^2*A^4*E 0 := h₀
    _ ≤ 200*q^2*A^4*((C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ)))*Y) := by gcongr
    _ < Y := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hY hsmall

/-- Prove the median test on the canonical marked record law. -/
lemma film (division : MarkStripDivision) {μ : Measure Mark} [IsProbabilityMeasure μ]
    (hμ : 0 < chordClock μ) {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ frames flags) (m₀ : ℝ) :
    let v := centred (velocity ρ frames flags) m₀
    ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
      ∀ᶠ H : ℕ in atTop,
        let A := base H
        let q := momentOrder H
        ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
          ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ markUsable ρ frames flags m₀ h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T (m₀+u) ∘ tape
              ∀ m : ℝ, isMedian ρ F m → ∀ x : ℝ, 0 < x →
                x*(ρ.real {f | x < |F f-m|})^(1/q)/envelope h v a u T x ≤ A⁻¹ := by
  intro v a κ c ha hc' hκ hm₀
  obtain ⟨D,hD,hsel⟩ := select hμ hc m₀ a κ c ha hc' hκ hm₀
  obtain ⟨C₀,hC₀,hpart⟩ := markRanges μ hμ Film ρ frames flags hc m₀ a κ c ha hc' hκ hm₀
  obtain ⟨C,hC,hdiv⟩ := division D C₀ hD hC₀
  have hv : ConvexOn ℝ univ v := Track.convex (speed_convex hc .output) m₀
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,StripIteration.small hD hC,tendsto_natCast_atTop_atTop.eventually hsel,
    tendsto_natCast_atTop_atTop.eventually hpart,
    tendsto_natCast_atTop_atTop.eventually hdiv] with H hH hsmall sel part div
  intro A q
  have hq : 0 < q := pow_pos (by linarith : 0 < (H:ℝ)) _
  filter_upwards [sel,part,range_cutoff v a (periodRatio H)] with X h₁ h₂ ht
  intro T hT K ζ hk hz hz' h hu u hw hs F m hm x hx
  subst X
  by_contra! hf
  obtain ⟨b,z,r,hr,wit⟩ := h₁ T rfl K ζ hk hz hz' hu u hw hs m hm ⟨x,hx,hf⟩
  let S := fun t : Time => heightScale h v a u t r
  let W := fun t : Time => widthScale h v a u t r
  have sc := Median.scales hv hH hk hz hz' ht hr
  have hπ : 0 < r^(-q) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr.2.2.1) _
  have hν : ∀ x, v u + leftRate v u * (x-u) ≤ v x := by
    intro y
    linarith only [left_support hv u y]
  have rg : Ranges ρ T v m₀ a u C₀ A (periodRatio H) (r^(-q)) S W := by
    intro l hL i hi hi'
    have hp := (h₂ K ζ hk hz hz' hu u r hr l hL).2 (leftRate v u) hν i hi
    rw [hi'] at hp
    exact hp ⟨le_rfl,by linarith [T.coe_nonneg]⟩
  obtain ⟨hv',he,hd⟩ := steps hc hH hD hπ div sc rg wit
    (fun _ hL => widths hv hH hk hz hz' ht hr hL)
  let G := rampTail b m z q ∘ recordScore T (m₀+u)
  let E := fun d => pieceEnergy ρ tape G (length H T d) (count H d)
  exact impossible (H:=H) (E:=E) (D:=D) hC sc.main hπ hq hsmall wit.lower
    (wit.mom.2.2.1.trans hv') he
    (fun d h => (hd d h).1.trans (add_le_add le_rfl (hd d h).2))

end TetrominoDeposition.Sh.Link.Marked.Iterate
