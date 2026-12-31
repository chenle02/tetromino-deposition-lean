/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Choose the count constant before the failure
tolerance and the radius gap. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofLive
public import TetrominoDeposition.Sh.UprightRefillProofOneWidth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b₀ : ℝ}

lemma monitor_of (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2))
    (hE : Counting.Estimate.{u} S (g 0)) (hI : Cylinder.Inside.{u} S)
    (s : Schedule) (hv : s.v = g 0) : s.monitor.{u} S ρ ζ b₀ := by
  intro q hq
  obtain ⟨G,K,hK,hcount⟩ := count_supply hs hE s.cost
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  let τ := q^2/(4*(K.toReal+1))
  have hτ : 0 < τ := by positivity
  have hτK : 4*(τ*K.toReal) ≤ q^2 := by
    have h₁ : 4*(τ*(K.toReal+1)) = q^2 := by
      unfold τ
      field_simp
    nlinarith
  obtain ⟨p,hp,-,hfail⟩ := ExteriorPrice.calibrate hs hI (show 1 < s.D by linarith [s.margin])
    (half_pos hτ) (show 0 < s.w/20 by linarith [s.width])
    (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  obtain ⟨γ,k,hγ,hg,hσ,hk,hsep⟩ := s.separated hs (show 0 < 2*p by positivity)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hcount.and hfail)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    (mesh_room (ζ := ζ) hs hρ t))
  refine ⟨γ,2*(1+K.toReal),k,n₀,hγ,by positivity,hk,(hn n₀ le_rfl).1,?_⟩
  intro Ω _ P _ N hc d hn₀ hd
  have hr := (hn d.n hn₀).2 d rfl hd
  have htime := fun j hj => ht _ (hr j hj).1
  have hct := fun j hj => (htime j hj).1 Ω P N hc
  obtain ⟨I,T,hsig,hnest⟩ := nested_events (s := s) (G := G) hc hs k hK hq hτ hτK hr
    (fun j hj => ⟨(hct j hj).1,hv.symm ▸ (hct j hj).2 d⟩)
    (fun j hj => (htime j hj).2)
  obtain ⟨X,hx,hxy⟩ := renewals hc S d s.D
  have : IsProbabilityMeasure (clockLaw P N) := by
    rw [← hx.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hx.measurable.aemeasurable).mpr inferInstance
  exact ⟨clockLaw P N,X,_,_,_,hx,hnest,hxy.mono fun _ hy =>
    Schedule.track hs hd hr hsig hx hsep hg hσ hy⟩

theorem meetings (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2))
    (hE : Counting.Estimate.{u} S (g 0)) (hI : Cylinder.Inside.{u} S)
    (hp : Positive.{u} S ρ ζ b₀) (hR : Regular.{u} S (g 0) ρ ζ b₀)
    (hP : Replace S (g 0) ρ ζ b₀) : Meetings.{u} S ρ ζ b₀ :=
  two_widths hs hp (one_width hρ hR hP (monitor_of hs hρ hE hI))

end TetrominoDeposition.Sh.Upright.Refill
