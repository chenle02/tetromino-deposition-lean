/-
Le Chen. Choose the ramp on the first projection of two films. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesWitness

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma select :
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks α ρ frames flags →
      let v := velocity ρ frames (marks ∘ flags)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let q := momentOrder H
          let R := periodRatio H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable ρ frames flags h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T u ∘ tape
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian ρ F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(ρ.real {f | x < |F f-m|})^(1/q)/B x) →
                ∃ (b : Bool) (z r : ℝ),
                  let S := fun t : Time => heightScale h v a u t r
                  let W := fun t : Time => widthScale h v a u t r
                  Relevant h v a u T r ∧ rampLevel ρ F B b m z q r A D (S T) ∧
                  Witness α ρ T u b m z q A R (r^(-q)) D S W := by
  intro α hα ρ _ hc v a c ha hc' hx hy
  have hc₂ := pull_marked hc (measurePreserving_fst (ν:=ρ))
  have he := velocity_model hc₂ hc
  have choice := medianRamps α hα _ _ _ _ hc₂
  dsimp only at choice
  rw [he] at choice
  obtain ⟨D,hD,hd⟩ := choice a c ha hc' hx hy
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with H hH
  intro A q R
  filter_upwards [hH] with X hX
  intro T hT K ζ hk hz hz' h hu u hw hs F B m hm hf
  have hh := hX T hT K ζ hk hz hz' (product_usable hc (h:=h) hu) u hw hs
  rw [product_tape] at hh
  have hi : IdentDistrib (F ∘ Prod.fst) F (ρ.prod ρ) ρ :=
    film_law_of_mp measurePreserving_fst (film_score_ae hc T u)
  obtain ⟨b,z,r,hr,hl,hg,hch,hsh⟩ := hh m (median hi hm) (failure hi hf)
  refine ⟨b,z,r,hr,?_⟩
  simp only [comp_apply,← tape_eq] at hch
  exact extract (S:=fun t => heightScale h v a u t r) (W:=fun t => widthScale h v a u t r)
    hc (Real.rpow_pos_of_pos (by norm_num) _) hl hg hch hsh

end StripChoices

end TetrominoDeposition.Cell
