/-
Le Chen. Uniform lower cost outside a fixed tail in one starting bin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CheapPanel
public import TetrominoDeposition.Shells.Diameter.GridCover
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data slab grid grid_cover)
open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

def under (D : Data Ω) (a t R : ℝ) (J : Set ℤ) : Set Ω :=
  {ω | ∃ p : History, slab a t (D.read ω) p ∧ p.start ∈ J ∧ p.cost D.v < -(R*D.B t)}

lemma cheap_bin (hq : Quiet D) :
    ∃ τ C t₁ : ℝ, 0 < τ ∧ 0 < C ∧ D.S.t₀ ≤ t₁ ∧ ∀ t, t₁ ≤ t →
      ∀ a z R : ℝ, D.law.real (under D a t R {x | (x:ℝ) ∈ Ico z (z+D.W t)}) ≤
        Real.exp (-τ*R)*C := by
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hb⟩ := D.bins
  refine ⟨τ,C,t₁,hτ,hC,ht₁,?_⟩
  intro t ht a z R
  obtain ⟨Z,hZ,_,hi,he,hl⟩ := hb t ht a z
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht₁.trans ht))
  have hB : 0 < D.B t := D.physical.pos t ht₀
  have hW : 0 < D.W t := pow_pos hB 2
  have hu : D.μ.real {X | R ≤ Z X} ≤ Real.exp (-τ*R)*C :=
    (measure_ge_le_exp_mul_mgf R hτ.le hi).trans
      (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [D.transport (measurableSet_le measurable_const hZ)] at hu
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support,hq (a+t),hl] with ω hω hquiet hw
  rintro ⟨p,hp,hx,hc⟩
  obtain ⟨q,hq',hx',hc'⟩ := cheap_panel (D.cut _ hω.1) ht₀ hquiet hp D.v
  have hb' := hw.2 q hq' (hx'.symm ▸ hx)
  rw [hc'] at hb'
  rw [← neg_mul] at hc
  have hd : 0 ≤ |(q.displacement:ℝ)|/(2*D.W t) := by positivity
  change R ≤ Z (D.read ω)
  linarith only [hd,hb',(div_lt_iff₀ hB).mpr hc]

end TetrominoDeposition.Shells.Interior
