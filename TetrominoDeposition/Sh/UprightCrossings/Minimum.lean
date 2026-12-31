/-
Le Chen. T:sh-order, I13e–g. D2. An attained common minimum. Causality before each choice
of level. Book, Chapter 20. Adapts Sh.AnchorCrossings.Minimum.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Pay
public import TetrominoDeposition.Sh.UprightCrossings.Tube
public import TetrominoDeposition.Sh.UprightCrossings.Select

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {X X' Y Y' : Clock} {U : p.Idx → Points} {u u' : ℕ → ℝ} {j : ℕ}

def Path (p : Panels) (δ : ℝ) (l : Datum) (Y : AxisZ) (j : ℕ) (r : History) : Prop :=
  r.Across Y none (before p.a) (before (p.face j)) ∧ r.start = p.site l 0 ∧
  r.finish = p.port l j ∧ p.tube l (δ/10) r

lemma Fit.path_core (f : p.Fit c C δ) (hl : p.Admits l) (hj : j ≤ p.K) {r : History}
    (hr : p.Path δ l Y.1 j r) : r.Confined none p.core.sites := by
  apply f.kept hl _ _ hr.2.2.2
  · rw [hr.1.2.1]; exact le_rfl
  · rw [hr.1.2.2]; exact f.le_end hj

lemma Fit.carry (f : p.Fit c C δ) (hl : p.Admits l) (hj : j ≤ p.K)
    (hs : p.Samples U) (he : Agree p.core X.1 X'.1)
    (ha : Adds (p.changes l u U) X Y) (hb : Adds (p.changes l u' U) X' Y')
    (hu : ∀ i < j, u i = u' i) {r : History} (hr : p.Path δ l Y.1 j r) :
    p.Path δ l Y'.1 j r := by
  refine ⟨Diameter.splice_persist hr.1 ?_,hr.2⟩
  intro t h₁ h₂ e
  have h₃ : t ≤ p.face j := Interior.time_mono h₂
  have h₄ := f.path_core hl hj hr (before t) ⟨.inl rfl,hr.1.2.1.trans_le h₁,
    ((Diameter.splice_before_lt_after t).le.trans h₂).trans_eq hr.1.2.2.symm⟩
  rw [ha.2,hb.2]
  exact or_congr (he t ⟨Interior.time_mono h₁,h₃.trans (f.le_end hj)⟩ _ h₄)
    (hs.prefix f.hs hu h₃)

lemma Fit.common (f : p.Fit c C δ) (hl : p.Admits l) (hj : j ≤ p.K)
    (hs : p.Samples U) (he : Agree p.core X.1 X'.1)
    (ha : Adds (p.changes l u U) X Y) (hb : Adds (p.changes l u' U) X' Y')
    (hu : ∀ i < j, u i = u' i) {x : ℝ} (hm : p.minimum δ l Y.1 j x) :
    p.minimum δ l Y'.1 j x := by
  obtain ⟨⟨r,h₁,h₂,h₃,h₄,h₅⟩,hmin⟩ := hm
  have H := f.carry hl hj hs he ha hb hu (r := r) ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨r,H.1,h₂,h₃,h₄,h₅⟩,?_⟩
  rintro y ⟨w,hw,ha',hb',ht,rfl⟩
  have H' := f.carry hl hj hs (fun t a z b => (he t a z b).symm) hb ha
    (fun i h => (hu i h).symm) (r := w) ⟨hw,ha',hb',ht⟩
  exact hmin ⟨w,H'.1,ha',hb',ht,rfl⟩

lemma Fit.attain (f : p.Fit c C δ) (hl : p.Admits l) (hj : j ≤ p.K) {r : History}
    (hr : p.Path δ l Y.1 j r) : ∃ x, p.minimum δ l Y.1 j x := by
  obtain ⟨B,hB⟩ := length_bound Y.2 (show p.core.sites.Finite from Lines.window_finite _ _)
    (before p.a) (before (p.face j))
  let T : Set ℤ := {n | ∃ w, p.Path δ l Y.1 j w ∧ n = Bar.historyReward w}
  have hT : BddAbove T := by
    refine ⟨4*(B:ℤ),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have hb := hB w hw.1.1 hw.1.2.1.symm.le hw.1.2.2.le (f.path_core hl hj hw)
    exact (cash_bound hw.1.1).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hb) (by decide))
  have hne : T.Nonempty := ⟨_,r,hr,rfl⟩
  obtain ⟨n,⟨w,hw,rfl⟩,hn⟩ := Int.exists_greatest_of_bdd hT hne
  refine ⟨cost p.v w,⟨w,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,rfl⟩,?_⟩
  rintro _ ⟨q,hq,he,hg,ht,rfl⟩
  have hle : Bar.historyReward q ≤ Bar.historyReward w := hn _ ⟨q,⟨hq,he,hg,ht⟩,rfl⟩
  simp only [cost,History.duration,hq.2.1,hq.2.2,hw.1.2.1,hw.1.2.2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (by norm_num : (0:ℝ) ≤ 4)) _

lemma Fit.zero (f : p.Fit c C δ) (l : Datum) (Y : Clock) :
    p.minimum δ l Y.1 0 0 := by
  let k := before p.a
  let r : History := ⟨k,k,p.site l 0,[]⟩
  have hf : p.face 0 = p.a := by simp [face]
  have hr : r.Across Y.1 none k k := by
    refine ⟨⟨.inl rfl,.inl rfl,le_rfl,.nil,(fun _ h => by cases h),?_⟩,rfl,rfl⟩
    intro a b z ha hb hh
    obtain ⟨t,_,_,rfl,rfl,_⟩ := Diameter.splice_required.mp hh
    exact ((Diameter.splice_before_lt_after t).not_ge (hb.trans ha)).elim
  have ht : p.tube l (δ/10) r := by
    intro i hi
    have h : i = r.first := hi.2.2.antisymm hi.2.1
    rw [h,site_initial hr.1]
    change |((p.site l 0:ℝ)-p.z)/p.S.W p.r-l.at p.d ((p.a-p.a)/p.r)| ≤ _
    rw [sub_self,zero_div]; exact f.at_start l
  have he : r.finish = p.site l ((0:ℕ)*p.d/p.K) := by
    rw [show r.finish = p.site l 0 from site_initial hr.1]
    simp
  unfold minimum
  rw [hf]
  refine ⟨⟨r,hr,rfl,he,ht,by simp [cost,History.duration,Upright.pay,Bar.historyReward,r]⟩,?_⟩
  rintro _ ⟨w,hw,_,_,_,rfl⟩
  have hz : w.last = w.first := hw.2.2.trans hw.2.1.symm
  have hw' : w.steps = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ h => by
    have hb := step_bounds hw.1 h
    exact hb.1.not_ge (hb.2.trans_eq hz)
  simp [cost,History.duration,Upright.pay,Bar.historyReward,hz,hw']

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
