/- Le Chen. D1–D3, IV.1. Join to the nearest starting site with a bounded first segment.
Adapted from Shells.Repeat.Terminal. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.RepeatBead
public import TetrominoDeposition.Shells.Repeat.Terminal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

namespace Repetition

open Variables (cut_endpoints join_endpoints)
open CuttingPlanarity (cutting)
open Repeat (time_mono before_mono Price)

variable {X : AxisZ} {Φ : ℝ → ℝ → ℝ} {v a s L δ ε e κ K q β H r : ℝ} {I₀ I₁ : Set ℤ}
  {c : ℤ → ℝ} {y : ℤ}

/-- Every reward is nonnegative, so a subcost is at most the speed times the
duration. -/
lemma peak_duration {x z : ℤ} {b d : Layer} {p : History} (hv : 0 ≤ v)
    (hp : Endpoints X none b d x z p) (h : time d - time b ≤ L) (hL : 0 ≤ L) :
    Peak v (v*L) p := by
  refine ⟨mul_nonneg hv hL, fun f u hf hu hfu => ?_⟩
  have h1 : 0 ≤ Anchor.pay (p.restrict f u) := Nat.cast_nonneg _
  have h2 := time_mono (hp.1.2.1.symm.trans_le hf.2.1)
  have h3 := time_mono (hu.2.2.trans_eq hp.1.2.2)
  have h4 : v*(time u - time f) ≤ v*L := mul_le_mul_of_nonneg_left (by linarith) hv
  change v*(time u - time f) - _ ≤ _
  linarith

/-- The first L units of a path of charged height at most H are replaced by a
connection from the site of A nearest its start. -/
theorem terminal {A B : Set ℤ} (h : Local X Φ v a s L δ ε e κ I₀ I₁) (hP : Price Φ K q β)
    (hv : 0 ≤ v) (hβ : 0 < β) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L) (hLs : L ≤ s)
    (hc0 : ∀ x, 0 ≤ c x) (hI : ∀ x, c x ≤ H → x ∈ I₀)
    (hA : ∀ x, c x ≤ H → ∃ x' ∈ A, β*|(x':ℝ)-x| ≤ c x) (hA0 : ∀ x ∈ A, x ∈ I₁)
    (hlong : H + e < 3*β*L) (hcone : q*L + H/β ≤ κ*L) (hr : r ≤ H) (hy : y ∈ B)
    (hh : Height X v a c s y r) : Connects v a s (v*L+H) A B univ X := by
  obtain ⟨x, p, hp, ρ, hρ, hrρ⟩ := hh
  have hcut := cutting X
  have hL : 0 < L := hδ.trans_le hδL
  have hx : c x ≤ H := by linarith [hρ.1]
  have hρH : ρ ≤ H := by linarith [hc0 x]
  obtain ⟨x', hx', hd⟩ := hA x hx
  have m1 : before a ≤ before (a+L) := before_mono (by linarith)
  have m2 : before (a+L) ≤ before (a+s) := before_mono (by linarith)
  have oA : p.On none (before a) :=
    ⟨.inl rfl, hp.1.2.1.le, (m1.trans m2).trans_eq hp.1.2.2.symm⟩
  have oM : p.On none (before (a+L)) :=
    ⟨.inl rfl, hp.1.2.1.trans_le m1, m2.trans_eq hp.1.2.2.symm⟩
  have oB : p.On none (before (a+s)) :=
    ⟨.inl rfl, hp.1.2.1.trans_le (m1.trans m2), hp.1.2.2.ge⟩
  have k1 := cut_endpoints hcut hp.1.1 oA oM m1
  have k2 := cut_endpoints hcut hp.1.1 oM oB m2
  have e1 : p.site (before a) = x := by
    rw [← hp.1.2.1, CuttingPlanarity.site_initial hp.1.1]; exact hp.2.1
  have e2 : p.site (before (a+s)) = y := by rw [← hp.1.2.2]; exact hp.2.2
  rw [e1] at k1
  rw [e2] at k2
  set w := p.site (before (a+L))
  have hx1 : x ∈ I₁ := by
    have k0 := cut_endpoints hcut hp.1.1 oA oA le_rfl
    rw [e1] at k0
    exact h.reach _ _ _ _ _ le_rfl (m1.trans m2) k0 (hI x hx)
  -- the first L units are slow
  have slow : |(w:ℝ)-x| ≤ q*L := by
    by_contra h2
    have k7 := h.low _ _ _ _ _ le_rfl m2
      (show time (before (a+L)) - time (before a) ≤ L by change a+L-a ≤ L; linarith) k1 hx1
    rw [show time (before (a+L)) - time (before a) = L by change a+L-a = L; ring] at k7
    have k8 := hP.out L _ hL (not_le.1 h2).le
    have k9 : 4*β*L ≤ Φ L ((w:ℝ)-x) := le_trans (by nlinarith [abs_nonneg ((w:ℝ)-x)]) k8
    have k10 : (1-ε)*(4*β*L) ≤ (1-ε)*Φ L ((w:ℝ)-x) :=
      mul_le_mul_of_nonneg_left k9 (by linarith)
    have k11 := hρ.2 _ _ oA oM m1
    nlinarith [mul_pos hβ hL]
  have near : |(x':ℝ)-x| ≤ H/β := by
    rw [le_div_iff₀ hβ]; linarith
  have cone : |(w:ℝ)-x'| ≤ κ*L := by
    have : (w:ℝ)-x' = (w-x)-(x'-x) := by ring
    rw [this]
    linarith [abs_sub ((w:ℝ)-x) (x'-x)]
  obtain ⟨p', k3, -⟩ := h.up a L x' w le_rfl (by linarith) hδL le_rfl (hA0 x' hx') cone
  have k4 : Peak v ρ (p.restrict (before (a+L)) (before (a+s))) :=
    peak_cut hcut hp.1.1 oM oB hρ
  have k5 := join_endpoints hcut k3 k2
  refine ⟨_, k5.1, k5.2.1 ▸ hx', k5.2.2 ▸ hy, fun _ _ => mem_univ _, peak_mono (peak_join hcut k3 k2
    (peak_duration hv k3 ?_ hL.le) k4) (by linarith)⟩
  change a+L-a ≤ L; linarith

end Repetition

end TetrominoDeposition.Sh.Crossing.Confined.Gain
