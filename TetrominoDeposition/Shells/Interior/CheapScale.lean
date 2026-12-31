/-
Le Chen. A uniform cover bound before the scale comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CheapHalf
public import TetrominoDeposition.Shells.Interior.CheapWindow
public import TetrominoDeposition.Shells.Interior.CheapRare

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data)
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma cheap_scale (hf : BandFlow) (ht : CrossingTransfer D.μ D.v)
    (hp : Force D.law D.read D.S D.v) (hq : Quiet D)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (K*D.W t) →
      ∀ d : ℝ, d ≤ K*D.B t →
        D.law.real {ω | ¬ Light a (a+t) D.v d J (D.read ω) k} ≤ δ := by
  obtain ⟨R,hR,hr⟩ := cheap_window D hq K (half_pos hδ)
  obtain ⟨k,hk,hs⟩ := cheap_rare D ht hp hK (show 0 < 2*K+R by positivity) (half_pos hδ)
  refine ⟨2*k,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hr,hs] with t ht₀ hl hu a y J hJ hj d hd
  have hB : 0 < D.B t := D.physical.pos _ ht₀
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hl a y) (hu a y J hJ hj)).trans_eq (add_halves δ)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad
  have hx := D.cut _ hω.1
  obtain ⟨p,hp',ha,hc⟩ := (hf (D.read ω) hω.1 hx a (a+t)
    (lt_add_of_pos_right _ ht₀) J hJ D.v d _ (by positivity : 0 < 2*k)).resolve_left hbad
  apply or_iff_not_imp_left.mpr
  intro hgood
  have hb : Packed a (a+t) D.v (K*D.B t) J (D.read ω) (2*k) :=
    ⟨p,hp',ha,hc.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))⟩
  change ManyCrossings D.v a (a+t) ((2*K+R)*D.B t) J k (D.read ω)
  rw [add_mul,mul_assoc]
  refine cheap_many (by positivity) hb ?_ (fun _ h => cheap_start hx h)
  intro q hq' hstart
  exact le_of_not_gt fun h => hgood ⟨q,hq',hj hstart,h⟩

end TetrominoDeposition.Shells.Interior
