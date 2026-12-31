/- Le Chen. I12b. Uniform bound for starting sites, adapted from CutMass.Early.Reach. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Core

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

variable {g : ℝ → ℝ} {S : Scales} {C₀ c₀ R : ℝ} {d : Data} {m : Counts}

def Starts (d : Data) : Prop :=
  ∀ z, d.starts z → |(z : ℝ)| ≤ d.H

/-- A real reference size and varying a require the uniform upper
endpoint of the exponent interval in the scale ratio estimate. -/
lemma starts (hs : S.Physical g) (hC : 2 ≤ C₀) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ d : Data, r ≤ d.n → d.Allowed S C₀ c₀ → Starts d := by
  let e := 2*S.b + eta S/4
  have he : 0 < 1-e := by
    unfold e
    linarith [show eta S ≤ 1-2*S.b from min_le_right _ _,hs.b_lt]
  have ht := zero_lt_one.trans_le hs.t₀_ge
  have hb : 0 ≤ 2*S.b := by linarith [hs.a_pos,hs.ab]
  have hw : 0 < S.W S.t₀ := pow_pos (hs.pos _ ht) 2
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((tendsto_rpow_atTop he).eventually_ge_atTop
    (C₀ * S.R^2 * S.W S.t₀))
  refine ⟨max S.t₀ r,hs.t₀_ge.trans (le_max_left _ _),?_⟩
  intro d hn hd
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have hn' := ht.trans_le h₁
  have hw' : S.W d.n ≤ S.R^2 * d.n^(2*S.b) * S.W S.t₀ := by
    have hratio := (div_le_iff₀ (hs.pos _ ht)).mp (hs.ratios S.t₀ d.n le_rfl h₁).2.1
    have hpow := pow_le_pow_left₀ (hs.pos _ hn').le hratio 2
    have hp : (d.n/S.t₀)^(2*S.b) ≤ d.n^(2*S.b) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hn'.le hs.t₀_ge) hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (sq_nonneg S.R)) hw.le)
    rw [show (d.n/S.t₀)^(2*S.b) = ((d.n/S.t₀)^S.b)^2 by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring]
    exact hpow.trans_eq (by simp only [Scales.W,Variables.width]; ring)
  have hwidth : C₀ * d.n^d.a * S.W d.n ≤ d.H := by
    have hC' : 0 ≤ C₀ := by linarith
    have hw₀ : 0 ≤ S.W d.n := sq_nonneg _
    calc C₀ * d.n^d.a * S.W d.n ≤ C₀ * d.n^(eta S/4) *
          (S.R^2 * d.n^(2*S.b) * S.W S.t₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
              hd.1 hd.2.2.2.1.2) hC') hw' hw₀ (by positivity)
         _ = (C₀ * S.R^2 * S.W S.t₀) * d.n^e := by unfold e; rw [Real.rpow_add hn']; ring
         _ ≤ d.n^(1-e) * d.n^e := mul_le_mul_of_nonneg_right (hr _ h₂) (by positivity)
         _ = d.n := by rw [← Real.rpow_add hn']; simp
         _ ≤ d.H := hd.2.1
  have hgap (i : Fin d.list.size) : (d.list.j : ℝ) - d.list.site i ≤ d.H :=
    (hd.2.2.2.2.2 i).2.2.trans hwidth
  have hj : (d.list.j : ℝ) ∈ Icc 0 (d.H : ℝ) := by
    rcases hd.2.2.2.2.1 with hj|⟨i,hi⟩
    · simp [hj]
    · have hpos : (d.list.site i : ℝ) < d.list.j := by exact_mod_cast (hd.2.2.2.2.2 i).1
      have hk := hgap i
      rw [hi,Int.cast_zero] at hpos hk
      exact ⟨hpos.le,by linarith⟩

  rintro z (rfl | ⟨i,rfl⟩)
  · rw [abs_of_nonneg hj.1]; exact hj.2
  · have hpos : (d.list.site i : ℝ) < d.list.j := by exact_mod_cast (hd.2.2.2.2.2 i).1
    rw [abs_le]
    constructor <;> linarith [hj.1,hj.2,hgap i]

end TetrominoDeposition.Sh.Upright.Cuts
