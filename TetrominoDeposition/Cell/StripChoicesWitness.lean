/-
Le Chen. The single ramp used on every grid. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

structure Witness (α : unitInterval) (ρ : Measure Film) (T : Time) (u : ℝ) (b : Bool)
    (m z q A R π D : ℝ) (S W : Time → ℝ) : Prop where
  positive : 0 < z
  lower : S T/(10*A^2) ≤ z
  sides : ∀ i ∈ Set.Icc (1:ℕ) 3,
    sideMass ρ (recordScore T u ∘ tape) b m ((1-(i:ℝ)/q)*z) ≤ D*π
  mom : rampMoment ρ (rampTail b m z q ∘ recordScore T u ∘ tape) z q π D (S T)
  change : ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
    childChanges ρ α T ((i:Time)*s) s u b m z q (A^2*S s) R π D (S T)
  shifts : ∀ s l : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
    ∀ j : ℕ, 0 < j → (j:Time)*s = T →
    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
      let G := rampTail b m z q ∘ recordScore T u
      let Y := fun i : ℕ => G ∘ slideRecord ((i:Time)*s) s k ∘ tape
      (∑ i ∈ Finset.range j, ∫ f, (G (tape f)-Y i f)^2 ∂ρ) ≤ D*A^(-(590:ℝ))*(S T)^2*π

lemma product_tape :
    (fun p : Film × Film => ((frames ∘ Prod.fst) p,marks ((flags ∘ Prod.fst) p))) =
      tape ∘ Prod.fst := by
  funext p
  exact (tape_eq p.1).symm

lemma extract {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) {T : Time} {u : ℝ} {b : Bool}
    {m z q r A R D : ℝ} {B : ℝ → ℝ} {S W : Time → ℝ} (ha : 0 < A) :
    let P := ρ.prod ρ
    let F := recordScore T u ∘ tape ∘ Prod.fst
    let G := rampTail b m z q ∘ F
    let π := r^(-q)
    rampLevel P F B b m z q r A D (S T) →
    rampMoment P G z q π D (S T) →
    (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
      childChanges ρ α T ((i:Time)*s) s u b m z q (A^2*S s) R π D (S T)) →
    (∀ s l d : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
      (d:ℝ) = (l:ℝ)*A^800 → ∀ j : ℕ, 0 < j → (j:Time)*s = T →
      ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
        let L := fun i : ℕ => rampTail b m z q ∘ recordScore T u ∘
          slideRecord ((i:Time)*s) s k ∘ tape ∘ Prod.fst
        shiftRamp P G L j A π D (S T) (S d)) →
    rampLevel ρ (recordScore T u ∘ tape) B b m z q r A D (S T) ∧
    Witness α ρ T u b m z q A R π D S W := by
  intro P F G π hl hm he ht
  have h : IdentDistrib F (recordScore T u ∘ tape) P ρ :=
    film_law_of_mp measurePreserving_fst (film_score_ae hc T u)
  have ll := level h hl
  refine ⟨ll,ll.1,ll.2.2.2.2.1,ll.2.2.2.2.2,moment (h.comp (ramp_meas b m z q)) hm,he,?_⟩
  intro s l hr hs j hj hT k hk
  let d : Time := ⟨(l:ℝ)*A^800,by positivity⟩
  exact (shift hc T s u k b m z q j).symm.trans_le (ht s l d hr hs rfl j hj hT k hk).2

end StripChoices

end TetrominoDeposition.Cell
