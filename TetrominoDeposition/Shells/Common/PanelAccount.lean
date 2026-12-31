/-
Le Chen. The charges summed along a free segment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelCut
public import TetrominoDeposition.Shells.Common.PanelBin
public import TetrominoDeposition.Shells.Common.PanelRecord
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {μ : Measure AxisZ} {S : Scales} {v rate c C K u s y W : ℝ} {z : ℤ}
  {X : AxisZ} {p : History} {k : ℕ}

def record (S : Scales) (u s : ℝ) (z : ℤ) (p : History) : ℕ → ℤ :=
  idx S s z ∘ (p.site ∘ clip p u s)

lemma panel_account (E : Errors μ S v rate c C u s z) (hc : 0 < c)
    (hs : 0 < s) (hw : 1 ≤ S.W s)
    (hx : RegularAxis X) (hf : FiniteSearch X) (h : Cutting X)
    (hp : p.Valid X none) (j : ℕ) :
    let a := clip p u s
    let b := record S u s z p
    rate * (-(p.restrict (a j) (a (j+1))).cost v / S.B s) + c * stepSize (b j) (b (j+1))
      ≤ 4*c*E.Z j (b j) (b (j+1)) X := by
  intro a b
  rcases (clip_mono p u hs (Nat.le_succ j)).eq_or_lt with he|he
  · have hb : b j = b (j+1) := congrArg (fun x => idx S s z (p.site x)) he
    change a j = a (j+1) at he
    rw [he,hb,Diameter.splice_cost_zero h hp (clip_on hp u s (j+1))]
    simp only [stepSize,sub_self,abs_zero,neg_zero,zero_div,mul_zero,add_zero]
    exact mul_nonneg (by positivity) (E.nonneg _ _ _ _)
  obtain ⟨hl,hr⟩ := clip_inside he
  have ha := clip_on hp u s j
  have ha' := clip_on hp u s (j+1)
  obtain ⟨hq,hq₀,hq₁⟩ := Diameter.splice_restrict h hp ha.1 ha'.1
    ⟨ha.2.1,he.le,ha'.2.2⟩
  have ht := E.bound X hx hf j (b j) (b (j+1)) (p.restrict (a j) (a (j+1)))
    ⟨hq.1,hl.trans_eq hq.2.1.symm,hq.2.2.trans_le hr,
      by rw [hq₀]; exact idx_mem hw z _,by rw [hq₁]; exact idx_mem hw z _⟩
  simpa only [History.cost,neg_sub,History.centered] using ht

lemma panel_total (E : Errors μ S v rate c C u s z) (hc : 0 < c)
    (hs : 0 < s) (hw : 1 ≤ S.W s) (hk : 1 ≤ k)
    (hx : RegularAxis X) (hf : FiniteSearch X) (h : Cutting X)
    (hp : Segment u (k*s) y W X p)
    (hg : X ∉ RecordBad E.Z K k (idx S s z p.start)) :
    ∃ d : ℝ, 0 ≤ d ∧ |(p.displacement:ℝ)| ≤ 2*S.W s*(d+k) ∧
      rate*(p.centered v / S.B s) + c/2*d ≤ 4*c*(K*k) := by
  let a := clip p u s
  let b := record S u s z p
  obtain ⟨ha,hk'⟩ := clip_ends hk hp
  have hi : p.site (a 0) = p.start := by unfold a; rw [← ha,← Diameter.splice_start h hp.1]
  have hj : p.site (a k) = p.finish := by unfold a; rw [← hk']; rfl
  have hb : b 0 = idx S s z p.start := congrArg (idx S s z) hi
  refine ⟨distance k b,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_,?_⟩
  · rw [History.displacement,Int.cast_sub,← hi,← hj]
    exact total_distance hw z k (p.site ∘ a)
  have hsum := Finset.sum_le_sum (s := Finset.range k) fun j _ =>
    panel_account E hc hs hw hx hf h hp.1 j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_neg_distrib,
    Selected.panel_cost_sum h hp.1 (clip_mono p u hs) (fun i => (clip_on hp.1 u s i).1)
      ha hk' v,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have ht : (∑ j ∈ Finset.range k, E.Z j (b j) (b (j+1)) X) ≤
      K*k + (1/8)*distance k b := le_of_not_gt fun hbad => hg ⟨b,hb,hbad⟩
  rw [History.cost,neg_sub] at hsum
  unfold History.centered
  unfold distance at ht ⊢
  linarith only [hsum,mul_le_mul_of_nonneg_left ht hc.le]

end TetrominoDeposition.Shells.Common
