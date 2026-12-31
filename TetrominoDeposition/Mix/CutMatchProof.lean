/-
Le Chen. The proof of `CutMatchSupply`: the matching of two windows with constants common to
all fractions, from the eight changes at one radius and the joining at one radius. The constants are
chosen before the fraction, and the scale is large from one radius on for all fractions.
-/
module

public import TetrominoDeposition.Mix.CutMatchGlue
public import TetrominoDeposition.Mix.CutMatchFilled
public import TetrominoDeposition.Mix.CutMatchChanges
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Exchange.MatchFromJoining

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Ages (Diagram)
open Cell (Copies Tag fillAt)
open Shells Shells.Variables Shells.Lines

/-- The matching at one radius from the eight changes and the joining there. -/
theorem match_of {μ : Measure Cell.AxisZ} {v : ℝ} {U : Units} {E : Bounds}
    {Φ : Finset (ℝ × ℝ × ℝ)} {D₀ D ξ win ξ' h τ η q M Dc δ Hc e : ℝ} (hr : 0 < U.r) (hh : 0 < h)
    (hh1 : h < 1/2)
    (H5 : EightChanges μ v (spans U 0) U.r Dc D δ Hc e η q M)
    (H4 : ∀ (N : ℝ) (σ : Fin 4 → ℝ), (∀ i, 10*Hc ≤ σ i) →
      Joined E Φ (spans U N) v Dc D₀ D ξ ξ' win h τ δ Hc e U.r σ) :
    CutMatch μ v U E Φ D₀ D ξ win ξ' h τ η q M := by
  obtain ⟨σ,hσ,A,iA,ρ,iρ,pts,c,hc,hs,H6⟩ := H5
  refine ⟨∑ i, σ i,A,iA,ρ,iρ,pts,c,⟨hc.meas,hc.reads,hc.inside,hc.adds⟩,fun θ _ hθ => ?_⟩
  obtain ⟨hd,G,hG,hG1,hGs,H7⟩ := H6 θ hθ
  refine ⟨hd,G,hG,hG1,hGs,?_⟩
  filter_upwards [H7] with X hX hXG L N R s hL hLτ ho hA
  have reg (Y : Exchange.Clock × Exchange.Clock) (k : Bool) : RegularAxis (side k (values Y)) := by
    rw [side_values]
    exact (side k Y).2
  obtain ⟨l,hl,H8⟩ := H4 N σ hσ (values X) L R s (reg X) hL hLτ
    (fun k => ⟨(ho k).1.trans (side_values X k).symm,(ho k).2.good,(ho k).2.room,(ho k).2.sites,
      (ho k).2.paths,(ho k).2.options,(ho k).2.meets⟩) hA
  obtain ⟨H,hH,hHq,H9⟩ := hX hXG l hl
  refine ⟨H,hH,hHq,fun a ha f hf k k' t ht h1 h2 h3 h4 => ?_⟩
  refine H8 (values (c X a)) f (pts X a) ⟨reg _,fun k => (hc.inside X a k).1,hs X a,
    fun k q hq => ((hc.inside X a k).2 q hq).2.2,fun k t z => ?_⟩ hf (fun k k' i => ?_)
    k k' t ht h1 h2 h3 h4
  · rw [side_values,side_values]
    exact hc.adds X a k t z
  · have rf (m : Bool) : RegularAxis (side m (fillAt (hole (spans U N) U.r D h) (values X) f)) := by
      have := (hf m m).1
      rwa [cutAssigned,ite_eq_left rfl] at this
    obtain ⟨g1,g2⟩ := strip_filled (S := spans U N) (v := v) (e := e) (s := σ i) (H := Hc) (D := D)
      hr hh.le hh1 (fun m => counted (reg (c X a) m)) (counted_filled (reg (c X a)) rf) k k' i
    obtain ⟨f1,f2⟩ := H9 a ha k k' i
    exact ⟨fun j => g1 _ (f1 j),g2 _ _ _ f2⟩

end TetrominoDeposition.Mix.CutMatching

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange Exchange.Match CutMatching

/-- **L:mix-match, L:mix-a73 and L:mix-a74**, with constants common to all fractions. -/
theorem cutMatchSupply.{v} : CutMatchSupply.{v} := by
  intro hS hL E
  obtain ⟨κ,p,s₀,hκ,hp,hs₀,hS⟩ := hS
  obtain ⟨c⟩ := radii E
  refine ⟨c.D₀,c.D₁,c.one₀,c.box.1.le,fun D hD ξ h0 h1 => ?_⟩
  obtain ⟨f⟩ := c.wide h0
  refine ⟨f.w,f.pos,f.quarter,fun ξ' h0' h' => ?_⟩
  obtain ⟨g⟩ := f.fine h0'
  refine ⟨g.tests D,g.h₀,g.tests_pos hD,g.posh,g.sixteenth,fun h hh hh' => ?_⟩
  obtain ⟨a⟩ := g.last
  refine ⟨a.τ,a.posτ,fun η hη hη1 => ?_⟩
  have hP := fun i => hL (stripSpan i) (span_cases i) c.Dc f.δs (c.Hc D) a.e (η/8) c.two f.δs_pos
    (by linarith [f.δs_quarter]) (c.Hc_large hD) a.pose (a.lines h1 h' D).2.2.2.2.2 (by linarith)
    (by linarith)
  choose C r₁ hC hr₁ hP using hP
  obtain ⟨T,hT⟩ := CutMatching.sizes g
  have hC0 (i : Fin 4) : 0 < C i := one_pos.trans_le (hC i)
  have hq : 0 < ∏ i, 1/C i := Finset.prod_pos fun i _ => one_div_pos.2 (hC0 i)
  have hM : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC0 i
  let T' := max T 1
  have hT' : 0 < T'/κ := div_pos (one_pos.trans_le (le_max_right _ _)) hκ
  refine ⟨_,_,max (Finset.univ.sup' ⟨0,Finset.mem_univ _⟩ r₁) (max s₀ ((T'/κ)^(1/p))),
    mul_pos hq hq,mul_pos hM hM,hs₀.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun S _ X r A hr hA => ?_⟩
  have k1 (i : Fin 4) : r₁ i ≤ r :=
    (Finset.le_sup' r₁ (Finset.mem_univ i)).trans ((le_max_left _ _).trans hr)
  have k2 : s₀ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have k3 : (T'/κ)^(1/p) ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hr0 : 0 < r := by linarith
  have big : T' ≤ A := by
    have e1 := ((hS S X r k2).2 A hA).1
    have e2 : T'/κ ≤ r^p := by
      calc T'/κ = ((T'/κ)^(1/p))^p := by
            rw [← Real.rpow_mul hT'.le,one_div_mul_cancel hp.ne',Real.rpow_one]
        _ ≤ r^p := Real.rpow_le_rpow (Real.rpow_nonneg hT'.le _) k3 hp.le
    exact ((div_le_iff₀' hκ).1 e2).trans e1
  have hA1 : 1 ≤ A := (le_max_right _ _).trans big
  have hAA : T ≤ A^2 := (le_max_left T 1).trans (big.trans (by nlinarith))
  have hα : (0:ℝ) < X.α := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have ur : 0 < (cutUnits X r A).r := div_pos hr0 hα
  have ub : 0 < (cutUnits X r A).b := div_pos (by linarith) hd
  have uw : 0 < (cutUnits X r A).w := by change 0 < A^2; positivity
  have := X.prob
  refine match_of ur hh (by linarith [g.sixteenth])
    (eightChanges X.clocks ur uw c.two (by linarith [c.box.2.1]) hC fun i =>
      hP i S X r A (k1 i) hA) fun N σ hσ =>
        joined hD h1 h0' h' hh hh' (hT (spans (cutUnits X r A) N) _ ur ub hAA) hσ

end TetrominoDeposition.Mix
