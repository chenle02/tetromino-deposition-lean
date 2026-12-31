/-
Le Chen. T:sh-order, I11c. Clipping and charging each subinterval of one segment. Book,
Chapter 20. Adapts Shells.Common.PanelAccount.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Cuts
public import TetrominoDeposition.Sh.UprightAddition.Errors
public import TetrominoDeposition.Shells.Common.PanelAccount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (idx idx_mem clip clip_mono clip_on clip_inside record stepSize
  RecordBad distance clip_ends total_distance)

variable {Ω : Type*} [MeasurableSpace Ω] {D : Supply Ω} {rate c C K u s y W : ℝ}
  {z : ℤ} {X : AxisZ} {p : History} {k : ℕ}

def Accurate (E : Errors D rate c C u s z) (X : AxisZ) : Prop :=
  ∀ (l : ℕ) i j p, Free.Between D.S (u+l*s) s z i j X p →
    rate * (score D.pay (D.v 0) p / D.S.B s) + c * stepSize i j ≤ 4*c*E.Z l i j X

lemma panel_account (E : Errors D rate c C u s z) (hc : 0 < c)
    (hs : 0 < s) (hw : 1 ≤ D.S.W s)
    (h : Cutting X) (good : Accurate E X)
    (hp : p.Valid X none) (j : ℕ) :
    let a := clip p u s
    let b := record D.S u s z p
    rate * (score D.pay (D.v 0) (p.restrict (a j) (a (j+1))) / D.S.B s) + c * stepSize (b j) (b (j+1))
      ≤ 4*c*E.Z j (b j) (b (j+1)) X := by
  intro a b
  rcases (clip_mono p u hs (Nat.le_succ j)).eq_or_lt with he|he
  · have hb : b j = b (j+1) := congrArg (fun x => idx D.S s z (p.site x)) he
    change a j = a (j+1) at he
    rw [he,hb,score_zero]
    simp only [stepSize,sub_self,abs_zero,zero_div,mul_zero,add_zero]
    exact mul_nonneg (by positivity) (E.nonneg _ _ _ _)
  obtain ⟨hl,hr⟩ := clip_inside he
  have ha := clip_on hp u s j
  have ha' := clip_on hp u s (j+1)
  obtain ⟨hq,hq₀,hq₁⟩ := Diameter.splice_restrict h hp ha.1 ha'.1
    ⟨ha.2.1,he.le,ha'.2.2⟩
  have ht := good j (b j) (b (j+1)) (p.restrict (a j) (a (j+1)))
    ⟨hq.1,hl.trans_eq hq.2.1.symm,hq.2.2.trans_le hr,
      by rw [hq₀]; exact idx_mem hw z _,by rw [hq₁]; exact idx_mem hw z _⟩
  exact ht

lemma panel_total (E : Errors D rate c C u s z) (hc : 0 < c)
    (hs : 0 < s) (hw : 1 ≤ D.S.W s) (hk : 1 ≤ k)
    (h : Cutting X) (good : Accurate E X)
    (hp : Segment u (k*s) y W X p)
    (hg : X ∉ RecordBad E.Z K k (idx D.S s z p.start)) :
    ∃ d : ℝ, 0 ≤ d ∧ |(p.displacement:ℝ)| ≤ 2*D.S.W s*(d+k) ∧
      rate*(score D.pay (D.v 0) p / D.S.B s) + c/2*d ≤ 4*c*(K*k) := by
  let a := clip p u s
  let b := record D.S u s z p
  obtain ⟨ha,hk'⟩ := clip_ends hk hp
  have hi : p.site (a 0) = p.start := by unfold a; rw [← ha,← Diameter.splice_start h hp.1]
  have hj : p.site (a k) = p.finish := by unfold a; rw [← hk']; rfl
  have hb : b 0 = idx D.S s z p.start := congrArg (idx D.S s z) hi
  refine ⟨distance k b,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_,?_⟩
  · rw [History.displacement,Int.cast_sub,← hi,← hj]
    exact total_distance hw z k (p.site ∘ a)
  have hsum := Finset.sum_le_sum (s := Finset.range k) fun j _ =>
    panel_account E hc hs hw h good hp.1 j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    score_sum D.pay (D.v 0) h hp.1 (clip_mono p u hs) (fun i => (clip_on hp.1 u s i).1)
      ha hk',← Finset.mul_sum,← Finset.mul_sum] at hsum
  have ht : (∑ j ∈ Finset.range k, E.Z j (b j) (b (j+1)) X) ≤
      K*k + (1/8)*distance k b := le_of_not_gt fun hbad => hg ⟨b,hb,hbad⟩
  unfold distance at ht ⊢
  linarith only [hsum,mul_le_mul_of_nonneg_left ht hc.le]

end TetrominoDeposition.Sh.A3
