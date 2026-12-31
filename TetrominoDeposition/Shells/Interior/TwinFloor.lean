/-
Le Chen. Use a fixed coarse subdivision to bound the full cost from below. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinSupply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_floor {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∀ a,
      D.law.real {ω | ¬ PanelFloor (D.read ω) a T D.v (K*D.W T) (H*D.B T)} ≤ δ := by
  obtain ⟨L,r,hL,hr,hs⟩ := twin_supply D hK
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((twin_rate_small K).eventually (gt_mem_nhds hδ))).exists
  refine ⟨L*m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((m:ℝ)*r)] with T hT
  intro a
  have hm₀ : (0:ℝ) < m := by positivity
  let t := T/m
  have heq : (m:ℝ)*t = T := mul_div_cancel₀ T hm₀.ne'
  have hr' : r ≤ t := (le_div_iff₀ hm₀).mpr ((mul_comm r (m:ℝ)).trans_le hT)
  have ht := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hr.trans hr'))
  have htT : t ≤ T := (le_mul_of_one_le_left ht.le (Nat.one_le_cast.mpr hm)).trans_eq heq
  refine (measureReal_mono ?_).trans ((hs m hm t hr' a).trans he.le)
  intro ω hbad h
  change TwinControl _ _ _ _ _ _ _ _ _ at h
  rw [TwinControl,heq] at h
  apply hbad
  intro p hp hw
  have hu := h p hp hw
  have hn : 0 ≤ variation m (twinBins a t (D.W t) p) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlow : -(L*m) ≤ p.cost D.v / D.B t := by linarith only [hu,hn]
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (D.physical.mono ht (ht.trans_le htT) htT)
    (neg_nonpos.mpr (by positivity : 0 ≤ L*(m:ℝ)))).trans
    ((le_div_iff₀ (D.physical.pos _ ht)).mp hlow)

lemma TwinControl.bound {K L t v a B R W : ℝ} {m : ℕ} {X : AxisZ} {p : History}
    (h : TwinControl X a t v R W B L m) (hB : 0 < B)
    (hp : panel a (m*t) X p) (hs : p.start ∈ siteWindow 0 R) (hu : p.cost v ≤ K*m*B) :
    variation m (twinBins a t W p) ≤ 4*(K+L)*m := by
  linarith only [h p hp hs,(div_le_iff₀ hB).mpr hu]

end TetrominoDeposition.Shells.Interior
