/-
Le Chen. X10 from its two parts: the eight changes (probability) and the joining proposition
(paths). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Exchange.MatchFilled
public import TetrominoDeposition.Exchange.MatchChanges

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Exchange.Match

open Cell (Copies Tag fillAt)
open Shells Shells.Variables Shells.Lines

lemma side_values (X : Clock × Clock) (k : Bool) : side k (values X) = (side k X).1 := by
  cases k <;> rfl

/-- X10 from the eight changes and the joining proposition. -/
theorem matchSupply_of.{u} (hE : EightChanges.{u}) (hJ : JoiningSupply) : MatchSupply.{u} := by
  intro α hα Ω _ P _ N B hMC Q v S hS hP E
  obtain ⟨Dc,D₀,D₁,hDc,hD₀,hD₁,hDD,H1⟩ := hJ v S hS E
  refine ⟨D₀,D₁,hD₀,hD₁,fun D hD ξ hξ hξ1 => ?_⟩
  obtain ⟨w,hw,hw4,H2⟩ := H1 D hD ξ hξ hξ1
  refine ⟨w,hw,hw4,fun ξ' hξ' hξξ => ?_⟩
  obtain ⟨Φ,h₀,hΦ,hh₀,hh1,H3⟩ := H2 ξ' hξ' hξξ
  refine ⟨Φ,h₀,hΦ,hh₀,hh1,fun h hh hhh => ?_⟩
  obtain ⟨τ,hτ,δ,Hc,e,hδ,hδ1,hHc,he,heδ,r₁,H4⟩ := H3 h hh hhh
  refine ⟨τ,hτ,fun η hη hη1 => ?_⟩
  obtain ⟨q,M,r₀,hq,hM,hr₀,H5⟩ := hE α hα Ω P N B hMC S hS hP Dc D δ Hc e η hDc
    (hDD.trans_le hD) hδ hδ1 hHc he heδ hη hη1
  refine ⟨q,M,max r₀ r₁,hq,hM,hr₀.trans (le_max_left _ _),fun r hr => ?_⟩
  have hrt : S.t₀ ≤ r := hr₀.trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := one_pos.trans_le (hS.t₀_ge.trans hrt)
  obtain ⟨σ,hσ,A,iA,ρ,iρ,pts,c,hc,hs,H6⟩ := H5 r ((le_max_left _ _).trans hr)
  refine ⟨∑ i, σ i,A,iA,ρ,iρ,pts,c,hc,fun θ _ hθ => ?_⟩
  obtain ⟨hd,G,hG,hG1,hGs,H7⟩ := H6 θ hθ
  refine ⟨hd,G,hG,hG1,hGs,?_⟩
  filter_upwards [H7] with X hX hXG L R s hL hLτ ho hA
  have reg (Y : Clock × Clock) (k : Bool) : RegularAxis (side k (values Y)) := by
    rw [side_values]
    exact (side k Y).2
  obtain ⟨l,hl,H8⟩ := H4 r ((le_max_right _ _).trans hr) hrt σ hσ (values X) L R s (reg X) hL hLτ
    (fun k => ⟨(ho k).1.trans (side_values X k).symm,(ho k).2⟩) hA
  obtain ⟨H,hH,hHq,H9⟩ := hX hXG l hl
  refine ⟨H,hH,hHq,fun a ha f hf k k' t ht h1 h2 h3 h4 => ?_⟩
  refine H8 (values (c X a)) f (pts X a) ⟨reg _,fun k => (hc.inside X a k).1,hs X a,
    fun k q hq => ((hc.inside X a k).2 q hq).2.2,fun k t z => ?_⟩ hf (fun k k' i => ?_)
    k k' t ht h1 h2 h3 h4
  · rw [side_values,side_values]
    exact hc.adds X a k t z
  · have rf (m : Bool) : RegularAxis (side m (fillAt (hole S r D h) (values X) f)) := by
      have := (hf m m).1
      rwa [assigned,ite_eq_left rfl] at this
    have hh2 : h < 1/2 := by linarith
    obtain ⟨g1,g2⟩ := strip_filled (S := S) (v := v 0) (e := e) (s := σ i) (H := Hc) (D := D) hr0
      hh.le hh2 (fun m => counted (reg (c X a) m)) (counted_filled (reg (c X a)) rf) k k' i
    obtain ⟨f1,f2⟩ := H9 a ha k k' i
    exact ⟨fun j => g1 _ (f1 j),g2 _ _ _ f2⟩

/-- X10 from the joining proposition alone. -/
theorem matchSupply_of_joining.{u} (hJ : JoiningSupply) : MatchSupply.{u} :=
  matchSupply_of eightChanges hJ

end TetrominoDeposition.Exchange.Match
