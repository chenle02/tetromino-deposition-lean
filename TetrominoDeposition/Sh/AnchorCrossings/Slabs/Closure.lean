/- Le Chen. III.3, Chapter 20. Adapted from Shells.Costs.Closure. The probability transfer is
only for the final measurable event on stored records. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.SlabEvent
public import TetrominoDeposition.Sh.AnchorCrossings.Dual.Speed
public import TetrominoDeposition.Sh.AnchorCrossings.ClockSupply
public import TetrominoDeposition.Shells.Dual.Proof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.Crossing

open Shells
universe u

open Variables (Scales Shape)
open Cell (AxisZ)

/-- Keep the supporting multiplier before the tolerance. The constants
in this lemma refer to one clock realization, as in Parts.ForLaw. -/
theorem Slab.all_costs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v)
    (reg : ∀ᵐ w ∂P, RegularAxis (f w)) (hj : Slab.ShortAt P f S v)
    (ht : Slab.TiltAt P f S v) (hu : Slab.UpperAt P f S v) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε ∈ Ioo (0:ℝ) (1/4),
      ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
        ∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
          ∃ A : Set AxisZ, MeasurableSet A ∧
            (Diameter.Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
            P.real {w | f w ∉ A} ≤ C * Real.exp (-u) ∧
            ∀ X, RegularAxis X → X ∈ A → Slab.Estimate S (v 0) F ε C k a T y u X := by
  obtain ⟨B₀,hB₀,P₀,hP,hev⟩ := Dual.deterministicDual S v h
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp hev
  refine ⟨B₀,hB₀,fun ε hε => ?_⟩
  obtain ⟨δ,r₀,hδ,-,hbox⟩ := Slab.box_costs h ht reg hu hj hε.1 (hε.2.trans (by norm_num)) hP
  obtain ⟨F,hV,hq,hsl,hmax,-⟩ := hr₁ (max r₀ r₁) (le_max_right _ _)
  obtain ⟨C,k,hC,hk,hb⟩ := hbox F B₀ (max r₀ r₁) (le_max_left _ _) hV hq hsl hmax
  obtain ⟨C',hC',hs⟩ := Slab.slab_sum h.physical hC hb
  refine ⟨F,C'+1,k,hV,by linarith only [hC'],hk,fun T hT a y u hu => ?_⟩
  obtain ⟨A,hA,hloc,hin,hout⟩ := Slab.slab_event
    (w := v 0) (ε := ε) (a := a) (y := y) (k := k) (C := C') h.physical hV hδ hT hu
  refine ⟨A,hA,hloc,?_,hout⟩
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((hs T a y u hT hu).trans (mul_le_mul_of_nonneg_right (by linarith only [])
      (Real.exp_pos _).le))
  filter_upwards [reg] with w hw hn hfit
  exact hn (hin _ hw hfit)

/-- Supply the slab estimate from the three inputs. -/
theorem slabs : Slab.FromInputs.{u} := by
  intro hj ht hu v S hv hS Ω _ P _ N hn
  have h := anchorStanding hv hS hn
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  let f := Cell.stored N (fun _ => full)
  have hf : Measurable f := Cell.stored_meas hm
  have reg : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map f f w) := by
    filter_upwards [AxisShift.quiet_pair hm 0] with w hw
    exact hw.1
  obtain ⟨B₀,-,hcost⟩ := Slab.all_costs h reg (hj v S hv hS Ω P N hn)
    (ht v S hv hS Ω P N hn) (hu v S hv hS Ω P N hn)
  obtain ⟨F,C,k,hV,hC,hk,hs⟩ := hcost (1/8) (by constructor <;> norm_num)
  have hc : Parts.Continuation v F.Φ F.q :=
    ⟨hV.q_pos,F.slope,hV.slope_pos,fun t x ht => ⟨hV.dual t x ht.le,hV.cone t x ht⟩⟩
  refine ⟨F.Φ,F.q,C,k,hc,hC,hk,fun T hT a y u hu => ?_⟩
  obtain ⟨A,hA,hloc,hp,hout⟩ := hs T (hS.t₀_ge.trans hT) a y u hu
  refine ⟨A,hA,hloc,?_,fun X hX _ hXA => hout X hX hXA⟩
  change ((P.map f).prod (P.map f)).real Aᶜ ≤ _
  rw [Measure.map_prod_map P P hf hf,Measure.real,Measure.map_apply (hf.prodMap hf) hA.compl]
  exact hp

end TetrominoDeposition.Sh.Crossing
