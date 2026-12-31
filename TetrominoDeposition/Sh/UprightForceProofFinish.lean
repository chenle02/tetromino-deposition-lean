/-
Le Chen. T:sh-order, I10f. Uniform constants on all clock spaces and all deterministic
panels. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofUniform
public import TetrominoDeposition.Sh.UprightForceProofAxis
public import TetrominoDeposition.Sh.UprightForceProofLoss
public import TetrominoDeposition.Sh.UprightForceProofNarrow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Repetition (copies)

universe u

/-- The constants are chosen on one law, before quantifying over the
panels, the site or centre, and the realization of the clocks. -/
theorem transfer {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    {Ω₀ : Type u} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {N₀ : Ω₀ → Counts} (h₀ : Clocks P₀ N₀)
    (hr : AxisReturn ((P₀.prod P₀).map (copies N₀)) S (g 0))
    (hg : AxisGain ((P₀.prod P₀).map (copies N₀)) S (g 0))
    (hl : LossLower.{u} S (g 0)) :
    GainOnReturn.{u} S (g 0) ∧ ForceBounds.{u} S (g 0) := by
  constructor
  · intro H hH
    obtain ⟨p,t₁,hp,ht₁,h⟩ := hr H hH
    refine ⟨p,t₁,hp,ht₁,?_⟩
    intro t ht e a b hab i Ω _ P _ N hn
    refine ⟨return_test hn _ _ a b i,?_⟩
    have ht' := hs.t₀_pos.trans_le (ht₁.trans ht)
    rw [return_prob hn hab ht' i,← links_prob hn (odds_reads _ _ _ _ _ _),← same_law h₀ hn]
    exact h t ht _ i
  · intro A H hA hH
    obtain ⟨D,p,t₁,hD,hp,ht₁,h⟩ := hg A H hA hH
    obtain ⟨q,t₂,hq,_,l⟩ := hl A H hA hH
    refine ⟨D,min p q,max t₁ t₂,hD,lt_min hp hq,ht₁.trans (le_max_left _ _),?_⟩
    intro t ht e a b hab z I J Ω _ P _ N hn
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
    refine ⟨⟨gain_test hn _ _ a b I J,(min_le_left _ _).trans ?_⟩,
      ⟨loss_test hn _ _ a b I,(min_le_right _ _).trans (l t h₂ e a b hab z Ω P N hn)⟩⟩
    obtain ⟨E,hE,hpE⟩ := h t h₁ (-((e:ℝ)+t)) z
    have ht' := hs.t₀_pos.trans_le (ht₁.trans h₁)
    rw [gain_prob hn hab ht',← links_prob hn hE,← same_law h₀ hn]
    exact hpE

theorem force {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u}) (hs : S.Physical g)
    (hg : Speed.{u} g) (hf : FlatMoments.{u}) (ht : FixedTails.{u} (g 0) S.B)
    (hp : Preliminary.{u} S.B) (hc : SlabCosts.{u} S g) (hr : RepeatedBarriers.{u} S (g 0))
    (assoc : AssociatedClocks.{u}) (box : BoxLaws.{u}) :
    NarrowShortfall.{u} S (g 0) ∧ GainOnReturn.{u} S (g 0) ∧ ForceBounds.{u} S (g 0) := by
  have h : Dual.Standing S g := ⟨hs,hg.1,hg.2.1⟩
  have hn := (shortfall paths hs hg hf hp).1
  refine ⟨hn,?_⟩
  by_cases he : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨Ω,m,P,inst,N,hN⟩ := he
    have hw := wide hs hn assoc box
    obtain ⟨hret,hgain⟩ := axis_supply paths h ht hc hr hw hN
    exact transfer hs hN hret hgain (loss_lower paths h hc hw assoc box)
  · -- Both clauses test only realizations of the clock law.
    constructor
    · intro H _
      refine ⟨1,S.t₀,one_pos,le_rfl,?_⟩
      intro t _ e a b _ i Ω m P inst N hN
      exact (he ⟨Ω,m,P,inst,N,hN⟩).elim
    · intro A H _ _
      refine ⟨A+1,1,S.t₀,lt_add_one _,one_pos,le_rfl,?_⟩
      intro t _ e a b _ z I J Ω m P inst N hN
      exact (he ⟨Ω,m,P,inst,N,hN⟩).elim

end TetrominoDeposition.Sh.Upright.Forcing
