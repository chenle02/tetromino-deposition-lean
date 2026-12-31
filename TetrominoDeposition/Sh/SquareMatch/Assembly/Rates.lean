/- Le Chen. The rate choices. -/
module

public import TetrominoDeposition.Sh.SquareMatchTarget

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

open Anchor

/-- One rate serves and R1. -/
theorem diameter {S : Scales} {c₁ : ℝ} (h : Swap.DiameterRate.{u} S c₁) :
    Refill.Diameter.{u} S c₁ := by
  obtain ⟨C,T₀,hC,hT,h⟩ := h
  refine ⟨C,T₀,hC,hT,fun Ω _ P _ N hN d hd A _ hA => ?_⟩
  have hb := (h d.T hd Ω P N hN A hA).2
  set F := {ω | ∃ p q, (path (N ω) (pre d.T) (post 0) p ∧
    ∃ v, fromList A p v ∧ Vacancy.maximum (N ω) d.T A - v ≤ S.B ((d.T : ℝ)^(3/4 : ℝ))) ∧
    (path (N ω) (pre d.T) (post 0) q ∧
    ∃ v, fromList A q v ∧ Vacancy.maximum (N ω) d.T A - v ≤ S.B ((d.T : ℝ)^(3/4 : ℝ))) ∧
    ∃ c, p.On none c ∧ q.On none c ∧
      (d.T : ℝ)^(-c₁) * S.W d.T < |(p.site c : ℝ) - q.site c|} with hF
  refine ⟨(toMeasurable P F)ᶜ,(measurableSet_toMeasurable P F).compl,?_,?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    exact hb
  · intro ω hω p q hp hq c h1 h2
    by_contra hn
    refine hω (subset_toMeasurable P F ?_)
    obtain ⟨hp,v,hv,hv'⟩ := hp
    obtain ⟨hq,w,hw,hw'⟩ := hq
    refine ⟨p,q,⟨hp,v,hv,hv'.2⟩,⟨hq,w,hw,hw'.2⟩,c,?_,?_,not_le.mp hn⟩
    · exact ⟨h1.2.1,hp.2.1.le.trans h1.2.2.1,h2.2.2.1.trans hp.2.2.ge⟩
    · exact ⟨h1.2.1,hq.2.1.le.trans h1.2.2.1,h2.2.2.1.trans hq.2.2.ge⟩

/-- B2–B4 give the cap rate at every larger exponent, so b₀ can also be
taken above the threshold of R1. -/
theorem cap (h : AnchorCutMass.{u}) {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g)
    (hS : S.Physical g) : ∃ b : ℝ, 0 < b ∧ ∀ b₀ : ℝ, b ≤ b₀ → Swap.CapRate.{u} S b₀ := by
  obtain ⟨-,-,K,hK,h⟩ := h g S hg hS 4 (1/4) (by norm_num) (by norm_num)
  obtain ⟨P₅,h5,hw,-,-,⟨b,hb,hm⟩,-⟩ := h K le_rfl
  refine ⟨b,h5.trans hb,fun b₀ h0 => ⟨K,P₅,hK,h5,hb.trans_le h0,hw,fun p J hp hJ => ?_⟩⟩
  obtain ⟨C,n₀,hC,hn,hu⟩ := hm p J hp hJ
  refine ⟨C,n₀,hC,hn,fun Ω _ P _ N hN d hd ha L hL => hu Ω P N hN d hd ha L (le_trans ?_ hL)⟩
  refine Real.rpow_le_rpow_of_exponent_le ?_ h0
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

end TetrominoDeposition.Sh.SquareMatch.Build
