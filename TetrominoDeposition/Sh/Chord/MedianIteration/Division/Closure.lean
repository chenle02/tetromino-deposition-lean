/-
Le Chen. P:sh-chord A4c. Single-division energy, with a constant independent of the mark law.
Book, Chapters 14 and 20. Adapted from Cell/StripDivisionProjection and StripDivisionClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Retained
public import TetrominoDeposition.Sh.Chord.MedianIteration.RampProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (childEnergy childEffect recordScore rampTail ramp_meas pairing across)

namespace Marked

variable {μ : Measure Mark}

lemma project [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {j n : ℕ} (hc : Inputs μ ρ frames flags)
    (hT : 0 < T) (hj : 0 < j) (hn : 0 < n) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (u : ℝ) (b : Bool) (m z q : ℝ) :
    let G := rampTail b m z q ∘ recordScore T u
    MemLp (G ∘ tape) 2 ρ →
    childEnergy ρ tape G s l j n = across j n (fun i k =>
      pairing ρ (G ∘ tape) (childEffect ρ tape G ((i:Time)*s) s ((k:Time)*l) l)) := by
  intro G hm
  have count := markChildCount.{0} μ Film ρ frames flags hc T hT u _ (ramp_meas b m z q)
  dsimp only at count
  have h := ((count hm s j hj ht).2.2.1 l n hn hs).2
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk =>
    (h i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)).2

end Marked

open Marked (Film frames flags retained independent visit_cost)
open Cell.StripDivision (total budget sum_bound scale cap)

theorem markStripDivision : MarkStripDivision := by
  intro D C₀ hd hc₀
  obtain ⟨c,hc,clip⟩ := markClipTranslations.{0} D hd
  let C := max (max c D) (13*C₀)
  have hcc : c ≤ C := (le_max_left c D).trans (le_max_left _ _)
  have hdc : D ≤ C := (le_max_right c D).trans (le_max_left _ _)
  have h₀ : 13*C₀ ≤ C := le_max_right _ _
  have hC := hc.trans hcc
  refine ⟨total C,by unfold total; nlinarith,?_⟩
  filter_upwards [visit_cost,eventually_ge_atTop (0:ℝ)] with H cost h0
  intro A R j n W L K T s l hT hj hn ht hs hna hjn hL hK μ _ ρ _ hρ v m₀ r u ν b
    m z q π S S₁ M w₀ w₁ B Y G X t a hz hq hπ hS hS₁ hB hratio hM hw hW hw₀
    hcut hm h₂ h₃ hp hb hshift hf
  obtain ⟨ha,har⟩ := scale h0
  have hr : 1 ≤ R := ha.trans har
  have hbp : 0 < B := mul_pos (pow_pos (zero_lt_one.trans_le ha) _) hS₁
  have hl := clip μ Film ρ frames flags hρ T s l j n hT hj hn ht hs b (m₀+u) m z q A R π S B M
    W L hz hq ha hjn hπ hS hbp hB (cap hratio) hM
  dsimp only at hl
  obtain ⟨hu,h₁,_,h₂',hi,h₃'⟩ := hl hm h₂
    (fun i h => (independent hρ (hp i h)).1)
    (fun i h k hk => (independent hρ (hb i h k hk)).2) hshift
  obtain ⟨F,hf,hf',hpart⟩ := hf
  obtain ⟨d,h₄,h₅⟩ := retained cost hρ ht hs hna hjn hL hK hr hC hdc h₀ hπ.le hS.le
    hS₁ hbp.le hB hw hW hw₀ hcut hf hf' hpart hm.1
    (h₃.trans (by gcongr))
    (fun i => (hi i.val i.isLt).1.trans (by gcongr))
    (fun i => (le_add_of_nonneg_left measureReal_nonneg).trans
      ((hi i.val i.isLt).2.trans (by gcongr)))
    (fun i k => hb i.val i.isLt k.val k.isLt)
    (fun i k => by
      obtain ⟨_,_,_,_,h₁',hu'⟩ := hu i.val i.isLt k.val k.isLt
      exact h₁'.trans (hu'.trans (by gcongr)))
  rw [Marked.project hρ hT hj hn ht hs (m₀+u) b m z q hm.1]
  exact (sum_bound h₁ h₂' h₃' h₄ h₅).trans (budget ha har hπ hS hc hcc hjn hratio)

end TetrominoDeposition.Sh.Link
