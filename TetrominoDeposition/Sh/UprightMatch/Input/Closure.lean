/-
Le Chen. T:sh-order, I14c, the input of J2. The matching input,
with all constants before the size, the cuts and the lists.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Success
public import TetrominoDeposition.Sh.UprightMatch.Input.Choice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)}

/-- The bulk need not have volume one. The square of its volume multiplies the
reference measure and so keeps every almost sure statement. -/
lemma typical_full [IsProbabilityMeasure κ] (hm : t.M.Law) (hg : t.B.Geometry)
    (ha : t.Allowed) (hn : 1 ≤ t.n) (hz : t.B.ζ < 1/2)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : ∀ τ : Measure Cut, IsProbabilityMeasure τ →
      Exchange.OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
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
    (hw : ∀ j ∈ t.indices, RadiusAt (F.at t.B) t.B.S v (radius j)) {err : ℝ}
    (h : ∃ V : Set Pairs, MeasurableSet V ∧ mass t Vᶜ ≤ ENNReal.ofReal err ∧
      ∀ x ∈ V, Both t F x) : MatchAt t κ c extra p err := by
  obtain ⟨G,op,law⟩ := hm.2.2.2.2 t.T
  have ha' := typical_full hm hg ha (by exact_mod_cast hn) hz op law hc hp
  obtain ⟨U,mU,hU,good⟩ := Radii.conull_meas ha'
  obtain ⟨V,mV,hV,accepted⟩ := h
  refine ⟨V ∩ U,mV.inter mU,?_,?_⟩
  · have e : (V ∩ U)ᶜ =ᵐ[t.law] Vᶜ := by
      filter_upwards [hU] with x hx
      simp [hx]
    unfold mass
    rwa [setLIntegral_congr e]
  · rintro x ⟨hx,hy⟩
    have h₁ := accepted x hx
    have h₂ := good x hy
    obtain ⟨bad,hbad,hsize,hrest⟩ := exceptions h₁
    exact ⟨fun j hj => works op hρ hn ht (hw j hj) h₁ h₂.xgood.point hj,bad,hbad,hsize,
      fun j hj he => successful op hg hρ hn ht (hw j hj) hp h₁ h₂ hj (hrest j hj he)⟩

/-- The smallest active radius passes the thresholds of W1 and W3. -/
theorem geometry {B : Swap.Setting} {M : Swap.Space} {g : ℝ → ℝ} {P₅ : ℝ}
    (paths : UprightPaths.{u}) (U : PriceUnits) (hs : B.S.Physical g)
    (eight : EightChanges.{u} B.S v) (hmass : Cuts.MassBound.{u} B.S 4 (1/4) P₅)
    (hr : InRange B) (hm : M.Law) (hgeo : B.Geometry) (hc : Chosen.{u} B F M v) :
    MatchingInput B M := by
  intro η hη
  have hρ := hr.1
  have hz : B.ζ < 1/2 := hr.2.1.2.trans_lt hρ.2
  obtain ⟨p,C,r₀,hp,hC,_,pool⟩ := pooled hm hgeo hρ hc eight hη
  obtain ⟨s₀,_,rad⟩ := hc.radii
  obtain ⟨J,K,d,hJ,hK,hd,ret⟩ := retained paths U hmass hs hr hm hc
  refine ⟨p,C,2*K*J,d/2,hp,hC,by positivity,by positivity,?_⟩
  have tend : Tendsto Nat.cast atTop (atTop : Filter ℝ) := tendsto_natCast_atTop_atTop
  have large := tendsto_rpow_atTop (show 0 < 1-B.ρ/2 by linarith [hρ.2])
  filter_upwards [ret,tend.eventually hc.tests,tend.eventually_ge_atTop 1,
    tend.eventually (large.eventually_ge_atTop r₀),
    tend.eventually (large.eventually_ge_atTop s₀)] with n hret tests hn hpool hrad
  obtain ⟨R,mR,κ,hκ,c,extra,pack⟩ := pool n hn hpool
  refine ⟨R,mR,κ,hκ,c,extra,pack.changes,pack.strips,?_⟩
  intro l t ha
  have hn' := zero_lt_one.trans_le hn
  have ht : 0 < t.T := hn'.trans_le (Swap.Restore.hor_one hn hr.2.1.1)
  refine match_at hm hgeo ha hn hz hρ.2 hc pack tests ?_
    (both U hm ht (fun k => (regime (t := t) hs hr hn ha k).1) hn' hJ hK (hret l ha))
  intro j hj
  exact rad _ (hrad.trans
    (radius_range (d := 1-B.ρ/2) (e := 1-B.ρ/4) (by linarith [hρ.2]) hn hj).1)

end TetrominoDeposition.Sh.Upright.Matching.Build
