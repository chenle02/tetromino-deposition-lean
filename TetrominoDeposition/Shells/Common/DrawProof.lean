/-
Le Chen. The local input test and the joint output event for a fixed centre. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Common.DrawMass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

variable {Ω : Type*} [MeasurableSpace Ω] {D : Supply Ω}
  {read : Reader} {k : Request → Rule} {r u b y W L h ξ K m B : ℝ}

lemma change_at (R : Rules D read k) (hb : 0 < b) (ht : b ≤ r/2)
    (hw : 4 ≤ W) (hm : 1 ≤ m) (hB : 0 < B) (hK : 1 ≤ K)
    (hh : 2*m*B ≤ h) (hl : h ≤ L)
    (hfit : Fit D.μ (D.v 0) B W m ξ K u y b L h) :
    Change D.P D.f D.μ read k (D.v 0) r B W m ξ K u y b L h := by
  have ht' := mul_pos (zero_lt_one.trans_le hm) hB
  have h₁ : 0 < h := by linarith only [ht',hh]
  have h₂ : 0 < h-m*B := by linarith only [ht',hh]
  obtain ⟨E,he⟩ := Transfers.success_reads (a := u) (b := u+b) (r := W) (y := y) D.speed h₁
  obtain ⟨H,hH,hlocal⟩ := requirements_read (u := u) (b := b) (y := y) D.speed hw h₁ h₂
    (h₁.trans_le hl)
  obtain ⟨hbound,hr⟩ := hfit E he
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hK)).trans_le hbound
  let q := ask u b y W E
  have hq : Admissible D.μ read q := R.admissible hb h₁ he hp
  obtain ⟨ha,heq,hp'⟩ := R.ask_event hb h₁ he
  have hf := R.fixed q hq
  have hmass : K⁻¹ ≤ (mass D.μ read q).toReal := by unfold q; rw [hp']; exact hbound
  let T := restrictedDraw read k u b y W E ⁻¹' Hᶜ
  have ht₀ : MeasurableSet T := (restricted_meas R.extract hb hf) hH.1.compl
  obtain ⟨hact,_,hc⟩ := fixed_props hf u
  have hag : ∀ᵐ w ∂D.P.prod (uniforms Unit),
      (D.f w.1,w.2) ∈ T ↔ actual read k q u (D.f w.1,w.2) ∉ H := by
    filter_upwards [hc] with w hw'
    exact (restricted_exact R.extract hb hlocal hw').not
  have hfail := drawn_failure hf ha hH.1 heq hp (hr H hH)
  have hsmall := same_failure ht₀ hact hH.1 hag hfail
  have hT (s) : (box u y r W).Local (fun X => (X,s) ∈ T) := by
    intro X Y hx hy he'
    exact congrArg (fun Z => Z ∈ Hᶜ) (restricted_local R.extract hb ht hw s X Y hx hy he')
  obtain ⟨G,hG,hg,hg₀,hpass⟩ := good_test ht₀ hsmall hT hag
  exact ⟨q,G,H,rfl,strip_sites _ _ _,hq,hmass,R.change q hq,hf,hG,hg,hg₀,hH,hlocal,hpass⟩

end TetrominoDeposition.Shells.Common
