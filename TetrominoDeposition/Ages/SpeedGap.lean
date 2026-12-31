/-
Le Chen. The two power bounds at every fixed fraction. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapHitPower
public import TetrominoDeposition.Ages.GapNoRow
public import TetrominoDeposition.Ages.GapSame
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- A single fraction determines the flat envelope and speed. Choose the
stationary law only for the realization used in the record argument. -/
theorem speed_gap {α : unitInterval} {a γ cap ζ A b L d D : ℝ}
    (hi : AgeInput.{v} α a γ) (ha : 0 < a) (hcap : cap ∈ Ioc (0:ℝ) 1)
    (hall : AllHorizons.{v} α a cap) (hζ : 0 < ζ) (hA : 1 < A)
    (hb : 0 < b) (hL : 0 < L) (hd : 0 < d) (hD : 0 < D)
    (hr : AtFraction.{v} α fun X => X.FlatRatios cap ζ A b L)
    (hs : AtFraction.{v} α fun X => X.StationaryBounds cap d D)
    (hf : FlatInput.{v} α) :
    ∃ ξ q e E : ℝ, 0 < ξ ∧ 1 < q ∧ 0 < e ∧ 0 < E ∧
      AtFraction.{v} α fun X => X.SpeedGap cap ξ q e E := by
  by_cases he : ∃ (S : Type v) (_ : MeasurableSpace S) (X : Diagram S), X.α = α
  case neg =>
    refine ⟨1,2,1,1,zero_lt_one,one_lt_two,zero_lt_one,zero_lt_one,?_⟩
    intro S m X hx
    exact (he ⟨S,m,X,hx⟩).elim
  obtain ⟨S,_,X,hx⟩ := he
  obtain ⟨h,c,C,hc,hC,hscore⟩ := hi.1
  obtain ⟨M,_,hM,_,hv⟩ := hi.2
  obtain ⟨k,K,hk,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  obtain ⟨r,t₀,hg,ht,hflat⟩ := hf
  obtain ⟨⟨⟨ν,hν⟩,hinv⟩,hinit⟩ := hflat S X hx
  let G : X.GapSetup ν cap := ⟨a,γ,c,C,M,k,K,ζ,A,b,L,d,D,
    ha,hcap,hc,hC,hM,hk,hK,hζ,hA,hb,hL,hd,hD,h,
    (hscore S X hx).1,(hscore S X hx).2.2,(hv S X hx).2.1,hh S X hx,
    hr S X hx,hs S X hx,hν,hinv ν hν⟩
  obtain ⟨ξ,q,e,E,hξ,hq,h₁,h₂,hgap⟩ := G.hit_power hg ht hinit (fun Y => Y.impossible G)
  exact ⟨ξ,q,e,E,hξ,hq,h₁,h₂,fun _ _ Y hy => speed_gap_same (hx.trans hy.symm) hgap⟩

end Diagram

end TetrominoDeposition.Ages
