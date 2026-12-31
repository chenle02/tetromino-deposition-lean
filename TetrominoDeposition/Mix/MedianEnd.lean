/-
Le Chen. `UniformMedian` from `UniformChoices`: the recursion over the 100 H divisions and the
passage from the model space to any space. Book, L:power-median, Step 4.
-/
module

public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Cell.StripIterationLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

theorem median_of_choices.{v} (unit : UniformChoices) : UniformMedian.{v} := by
  intro b hb
  obtain ⟨D,C,hD,hC,H₀,h⟩ := unit b hb
  obtain ⟨H₁,h₁⟩ := eventually_atTop.mp
    ((StripIteration.small hD hC).and (eventually_gt_atTop 0))
  refine ⟨max H₀ H₁,fun H hH => ?_⟩
  obtain ⟨T₀,hT₀,hh⟩ := h H ((le_max_left _ _).trans hH)
  obtain ⟨hsmall,hpos⟩ := h₁ H ((le_max_right _ _).trans hH)
  refine ⟨T₀,hT₀,?_⟩
  intro S _ X a hm T hT K ζ hz hz' p q hK u hu hs m hmed x hx
  by_contra! hf
  obtain ⟨Y,hN,hB,hv,hd⟩ := film_copy X
  have hT0 : 0 ≤ T := zero_le_one.trans (hT₀.trans hT)
  have he : IdentDistrib (zeroScore Y T u ∘ tape) (X.score 0 T u 0) Y.law X.law := by
    rw [← reading_film hN hB, zero_score Y hT0]
    exact (hd T u 0).symm
  rw [← hv] at hs hf
  obtain ⟨c,z,r,-,hS,hπ,hl,hg,hV,hE,hstep⟩ := hh Y a hN hB ((margin_copy hv).mp hm) T hT K ζ
    hz hz' (usable_copy hv hd hK) u hu hs m (StripChoices.median he hmed)
    (StripChoices.failure he ⟨x,hx,hf⟩)
  let Z := heightScale p Y.speed a u T r
  let π := r ^ (-q)
  let A := base H
  let G := rampTail c m z q ∘ zeroScore Y T u
  let j := fun d : ℕ => (2^H : ℕ) ^ (200 + 2000*d)
  let E := fun d => pieceEnergy Y.law tape G (Y.physical T / (j d : Time)) (j d)
  have hq : 0 < q := by unfold q momentOrder; positivity
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hY : 0 < π * Z^2 := mul_pos hπ (pow_pos hS _)
  have h₀ : π * Z^2 ≤ 200*q^2*A^4*E 0 :=
    StripIteration.lower hS hA hq hπ hl.2.2.2.2.1 (hg.2.2.1.trans hV)
  have hupp := StripIteration.iterate H E D C (π * Z^2) (zero_le_one.trans hC) hY.le
    (by rw [← mul_assoc _ π]; exact hE)
    (fun d hd => by
      rw [← mul_assoc _ π]
      exact (hstep d hd).1.trans (add_le_add le_rfl (hstep d hd).2))
  refine lt_irrefl (π * Z^2) ?_
  calc
    π * Z^2 ≤ 200*q^2*A^4*E 0 := h₀
    _ ≤ 200*q^2*A^4*((C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ)))*(π * Z^2)) := by gcongr
    _ < π * Z^2 := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hY hsmall

end TetrominoDeposition.Mix
