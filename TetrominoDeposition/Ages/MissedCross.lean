/-
Le Chen. A crossing missed by the full score requires a prefix shortfall. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PickedPrefix
public import TetrominoDeposition.Ages.OneSite
public import TetrominoDeposition.Ages.FirstHigh
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {e r w V B K ε p : ℝ} {F : Finset ℤ} {A : Set Ω}

lemma missed_cross (h : LineInput.{v}) (hk : X.KernelInput)
    (ho : X.OneSite r w V K ε) (hB : 0 < B) (hK : K ≤ B)
    (he : r ≤ e) (hp : p ∈ Icc 0 r)
    (ha : X.Reads (X.future (e-p)) A) (hs : A ⊆ X.highAt e w V (5*B) F p) :
    X.law.real (A ∩ (X.highAt e w V (3*B) F r)ᶜ) ≤ ε * X.law.real A := by
  let L := fun x => {ω | X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B)}
  have hr := sub_nonneg.mpr hp.2
  have hi := sub_nonneg.mpr he
  have ht := sub_nonneg.mpr (hp.2.trans he)
  have hL (x : ℤ) : X.Reads (X.past (e-p)) (L x) := by
    have hv := X.past_sees h hi hr (show e-r+(r-p) ≤ e-p by linarith)
    have hm := hv.score hk hi hr w x (fun b => -(2*B) < b - (r-p)*V)
      (fun _ _ h₁ h₂ => h₂.trans_le (sub_le_sub h₁ le_rfl))
    refine hm.compl.congr (Eventually.of_forall fun ω => ?_)
    simp only [L,mem_ofPred_eq,mem_compl_iff,not_lt]
  refine picked_prefix h ha
    (hitFrom_reads (X.future_sees h hk ht le_rfl p) hk ⟨hp.1,hp.2.trans he⟩ w V (5*B) F)
    hL ?_ ?_ ?_
  · filter_upwards [hk.1] with ω hω hA
    obtain ⟨y,hy,hy'⟩ := hs hA
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 (e-p) p w y
    exact ⟨x,y,hy,_,hx,hy'⟩
  · filter_upwards [hk.1] with ω hω _ hd x hx
    obtain ⟨y,hy,b,hb,hb'⟩ := hx
    have h₁ : X.score (e-r) r w y ω - r*V ≤ 3*B :=
      le_of_not_gt fun hz => hd ⟨y,hy,hz⟩
    change X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B)
    linarith only [h₁,hb',hb.extend_suffix hω.1 hω.2 hp.1 hp.2 he]
  intro x
  refine (measureReal_mono ?_).trans (ho _ ⟨hr,sub_le_self _ hp.1⟩ (e-r) x)
  intro ω hω
  change X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B) at hω
  change K < |X.score (e-r) (r-p) w x ω - (r-p)*V|
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith only [hK,hω,hB]

end Diagram

end TetrominoDeposition.Ages
