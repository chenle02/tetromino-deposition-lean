/- Le Chen. W-C at a fixed size and then at all large sizes. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Success
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Reduction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore
open Cell (fillAt Tag)

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {τ : Measure Cut}
  {j : ℕ} {x y : Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)} {a : A}

/-- The bulk need not have unit volume. Its square only multiplies the
reference measure and hence preserves every almost sure statement. -/
lemma typical_full [IsProbabilityMeasure κ] (hm : t.M.Law) (hg : t.B.Geometry)
    (ha : t.Allowed) (hn : 1 ≤ t.n) (hz : t.B.ζ < 1/2)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : ∀ τ : Measure Cut, IsProbabilityMeasure τ →
      OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hc : Chosen.{u} t.B F t.M v) (hp : Packet t.B F t.M v t.n p C η κ c extra) :
    ∀ᵐ x ∂t.law, Typical t F G v p κ c extra x := by
  by_cases h : t.scale = 0
  · have he : t.volume = 0 := Measure.measure_univ_eq_zero.mp h
    simp [Swap.Trial.law,Ordered.jointLaw,he]
  have := hm.1
  obtain ⟨τ,hτ,he,_⟩ := Swap.Trial.normalize hn hz h
  have hi := Swap.Trial.interior_ae (t := t) hm hn h he
  have e : t.law = (t.scale * t.scale) • Ordered.jointLaw τ t.M.μ := by
    unfold Swap.Trial.law Ordered.jointLaw
    rw [he,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_smul_left]
  rw [e]
  exact Measure.ae_smul_measure (typical_ae hm hg ha op (law τ hτ) hi hc hp) _

theorem match_at [IsProbabilityMeasure κ] (hm : t.M.Law) (hg : t.B.Geometry)
    (ha : t.Allowed) (hn : 1 ≤ (t.n : ℝ)) (hz : t.B.ζ < 1/2) (hρ : t.B.ρ < 1/2)
    (hc : Chosen.{u} t.B F t.M v) (hp : Packet t.B F t.M v t.n p C η κ c extra)
    (ht : AllTests t.B F v t.n)
    (ho : ∀ j ∈ t.indices, OriginalAt t F v j) {err : ℝ}
    (h : ∃ V : Set Pairs, MeasurableSet V ∧ t.mass Vᶜ ≤ ENNReal.ofReal err ∧
      ∀ x ∈ V, Both t F x) : t.MatchAt κ c extra p err := by
  obtain ⟨G,op,law⟩ := hm.2.2.2.2 t.T
  have ha' := typical_full hm hg ha (by exact_mod_cast hn) hz op law hc hp
  obtain ⟨U,mU,hU,good⟩ := Radii.conull_meas ha'
  obtain ⟨V,mV,hV,accepted⟩ := h
  refine ⟨V ∩ U,mV.inter mU,?_,?_⟩
  · have e : (V ∩ U)ᶜ =ᵐ[t.law] Vᶜ := by
      filter_upwards [hU] with x hx
      simp [hx]
    unfold Swap.Trial.mass
    rwa [setLIntegral_congr e]
  · rintro x ⟨hx,hy⟩
    have h₁ := accepted x hx
    have h₂ := good x hy
    obtain ⟨bad,hbad,hsize,hrest⟩ := exceptions h₁
    exact ⟨fun j hj => works op hρ hn ht h₁ h₂.xgood.point hj (ho j hj),bad,hbad,hsize,
      fun j hj he => successful op hg hρ hn ht hp h₁ h₂ hj (hrest j hj he)⟩

/-- The original threshold and the threshold chosen for the extra
strip tests can both be passed by the smallest active radius. -/
theorem geometry : AtGeometry.{u} := by
  intro g M B F c₁ inputs hg hs _ hr _ hm hgeo _ hc η hη
  have hρ : B.ρ ∈ Ioo 0 (1/2) := ⟨hr.1.1,(lt_min_iff.mp hr.1.2).1⟩
  obtain ⟨p,C,r₀,hp,hC,_,pool⟩ := pooled hm hρ hc hη
  obtain ⟨s₀,_,orig⟩ := hc.original
  obtain ⟨J,K,d,hJ,hK,hd,ret⟩ := retained inputs.laws inputs.mass hg hs hr hm hc
  refine ⟨p,C,2*K*J,d/2,hp,hC,by positivity,by positivity,?_⟩
  have tend : Tendsto Nat.cast atTop (atTop : Filter ℝ) := tendsto_natCast_atTop_atTop
  have large := tendsto_rpow_atTop (show 0 < 1-B.ρ/2 by linarith [hρ.2])
  filter_upwards [ret,tend.eventually hc.tests,tend.eventually_ge_atTop 1,
    tend.eventually (large.eventually_ge_atTop r₀),
    tend.eventually (large.eventually_ge_atTop s₀)] with n hret tests hn hpool horig
  obtain ⟨R,mR,κ,hκ,c,extra,pack⟩ := pool n hn hpool
  refine ⟨R,mR,κ,hκ,c,extra,pack.changes,pack.strips,?_⟩
  intro l t ha
  have hn' := zero_lt_one.trans_le hn
  have hz := zeta hr
  have ht : 0 < t.T := hn'.trans_le (hor_one hn hz.1)
  refine match_at hm hgeo ha hn hz.2 hρ.2 hc pack tests ?_
    (both inputs.laws hm ht ha hn' hJ hK (hret l ha))
  intro j hj
  have hl := (radius_range (d := 1-B.ρ/2) (e := 1-B.ρ/4) (by linarith [hρ.2]) hn hj).1
  exact orig _ (horig.trans hl) t.L ((n : ℝ)^(6 : ℝ))

end TetrominoDeposition.Sh.SquareMatch.Build
