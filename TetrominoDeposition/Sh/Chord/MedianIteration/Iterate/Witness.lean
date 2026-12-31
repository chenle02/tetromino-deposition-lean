/-
Le Chen. P:sh-chord A4c. Common marked ramp for all refinements. Book, Chapters 14 and 20.
Adapted from Cell/StripChoicesWitness and StripChoicesSelect.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked.Iterate

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

structure Witness (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Film)
    (T : Time) (u : ℝ) (b : Bool) (m z q A R π D : ℝ) (S W : Time → ℝ) : Prop where
  positive : 0 < z
  lower : S T/(10*A^2) ≤ z
  sides : ∀ i ∈ Set.Icc (1:ℕ) 3,
    sideMass ρ (recordScore T u ∘ tape) b m ((1-(i:ℝ)/q)*z) ≤ D*π
  mom : rampMoment ρ (rampTail b m z q ∘ recordScore T u ∘ tape) z q π D (S T)
  change : ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
    childChanges ρ μ T ((i:Time)*s) s u b m z q (A^2*S s) R π D (S T)
  shifts : ∀ s l : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
    ∀ j : ℕ, 0 < j → (j:Time)*s = T →
    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
      let G := rampTail b m z q ∘ recordScore T u
      let Y := fun i : ℕ => G ∘ slideRecord ((i:Time)*s) s k ∘ tape
      (∑ i ∈ Finset.range j, ∫ f, (G (tape f)-Y i f)^2 ∂ρ) ≤ D*A^(-(590:ℝ))*(S T)^2*π

lemma extract {μ : Measure Mark} [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ frames flags) {T : Time} {u : ℝ} {b : Bool}
    {m z q r A R D : ℝ} {B : ℝ → ℝ} {S W : Time → ℝ} (ha : 0 < A) :
    let P := ρ.prod ρ
    let F := recordScore T u ∘ tape ∘ Prod.fst
    let G := rampTail b m z q ∘ F
    let π := r^(-q)
    rampLevel P F B b m z q r A D (S T) →
    rampMoment P G z q π D (S T) →
    (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
      childChanges ρ μ T ((i:Time)*s) s u b m z q (A^2*S s) R π D (S T)) →
    (∀ s l d : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
      (d:ℝ) = (l:ℝ)*A^800 → ∀ j : ℕ, 0 < j → (j:Time)*s = T →
      ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
        let L := fun i : ℕ => rampTail b m z q ∘ recordScore T u ∘
          slideRecord ((i:Time)*s) s k ∘ tape ∘ Prod.fst
        shiftRamp P G L j A π D (S T) (S d)) →
    Witness μ ρ T u b m z q A R π D S W := by
  intro P F G π hl hm he ht
  have := law_instance ρ
  have h : IdentDistrib F (recordScore T u ∘ tape) P ρ :=
    MarkReplace.film_law_of_mp measurePreserving_fst (MarkReplace.film_score_ae hc T u)
  have ll := level h hl
  refine ⟨ll.1,ll.2.2.2.2.1,ll.2.2.2.2.2,moment (h.comp (ramp_meas b m z q)) hm,he,?_⟩
  intro s l hr hs j hj hT k hk
  let d : Time := ⟨(l:ℝ)*A^800,by positivity⟩
  exact (shift hc T s u k b m z q j).symm.trans_le (ht s l d hr hs rfl j hj hT k hk).2

/-- A single film law supplies the same level for all the partitions.
Use the product to make every independent replacement available. -/
lemma select {μ : Measure Mark} [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ)
    {ρ : Measure Film} [IsProbabilityMeasure ρ] (hc : Inputs μ ρ frames flags)
    (m₀ : ℝ) :
    let v := centred (velocity ρ frames flags) m₀
    ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin v a κ c →
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℝ in atTop,
        let A := base H
        let q := momentOrder H
        let R := periodRatio H
        ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
          ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ markUsable ρ frames flags m₀ h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let F := recordScore T (m₀+u) ∘ tape
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian ρ F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(ρ.real {f | x < |F f-m|})^(1/q)/B x) →
                ∃ (b : Bool) (z r : ℝ),
                  let S := fun t : Time => heightScale h v a u t r
                  let W := fun t : Time => widthScale h v a u t r
                  Relevant h v a u T r ∧
                  Witness μ ρ T (m₀+u) b m z q A R (r^(-q)) D S W := by
  intro v a κ c ha hc' hk' hmargin
  have := law_instance ρ
  have hc₂ := Median.pullInputs hc (measurePreserving_fst (ν:=ρ))
  have he : velocity (ρ.prod ρ) (frames ∘ Prod.fst) (flags ∘ Prod.fst) =
      velocity ρ frames flags := MarkReplace.velocity_model hc₂ hc
  have choice := markRamps.{0}.1 μ hμ _ _ _ _ hc₂ m₀
  dsimp only at choice
  rw [he] at choice
  obtain ⟨D,hD,hd⟩ := choice a κ c ha hc' hk' hmargin
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with H hH
  intro A q R
  filter_upwards [hH] with X hX
  intro T hT K ζ hk hz hz' h hu u hw hs F B m hm hf
  have hh := hX T hT K ζ hk hz hz' (product_usable hc (h:=h) hu) u hw hs
  have hi : IdentDistrib (F ∘ Prod.fst) F (ρ.prod ρ) ρ :=
    MarkReplace.film_law_of_mp measurePreserving_fst (MarkReplace.film_score_ae hc T (m₀+u))
  obtain ⟨b,z,r,hr,hl,hg,hch,hsh⟩ := hh m (median hi hm) (failure hi hf)
  refine ⟨b,z,r,hr,?_⟩
  exact extract (S:=fun t => heightScale h v a u t r) (W:=fun t => widthScale h v a u t r)
    hc (Real.rpow_pos_of_pos (by norm_num) _) hl hg hch hsh

end TetrominoDeposition.Sh.Link.Marked.Iterate
