/-
Le Chen. T:sh-order, I13e–g. D2. Old gaps after the last completion, and prices in a
single changed box. Book, Chapter 20. Adapts Sh.AnchorCrossings.Ordinary.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Links
public import TetrominoDeposition.Sh.UprightCrossings.LastHit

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

variable {X Y : Clock} {U : p.Idx → Points} {u : ℕ → ℝ} {j : ℕ}

def charge (p : Panels) (n m : ℕ) : ℝ :=
  (((n-m:ℕ):ℝ)+2) * (p.b.L*p.S.B p.s)

lemma Fit.unit_nonneg (f : p.Fit c C δ) : 0 ≤ p.b.L*p.S.B p.s :=
  mul_nonneg (by linarith [f.hL]) f.hB.le

lemma Fit.old (f : p.Fit c C δ) (hl : p.Admits l) (hi : p.input c X.1)
    (hj : j < p.K) (m : ℕ) (hm : m ≤ j)
    (a b : Layer) (_ : IsLayer none a) (_ : IsLayer none b)
    (h₁ : before (p.a+((m:ℝ)-1)*p.s) ≤ a) (h₂ : before p.a ≤ a)
    (h₃ : b ≤ before (p.a+j*p.s+p.s)) (r : History)
    (hr : r.Across X.1 none a b) (ht : p.tube l (δ/10) r) :
    -p.charge j m ≤ cost p.v r := by
  let k := m-1
  let n := j+1-k
  have hn : 1 ≤ n := by unfold n k; omega
  have he : k+n = j+1 := by unfold n k; omega
  have hl₁ : before (p.face k) ≤ r.first := by
    rw [hr.2.1]
    rcases m with _ | m
    · simpa [k,face] using h₂
    · simpa [k,face] using h₁
  have hl₂ : r.last ≤ before (p.face (j+1)) := by
    rw [hr.2.2,face_succ]; exact h₃
  have hl₃ : r.last ≤ after (p.face (k+n)) := by
    rw [he]; exact hl₂.trans (Diameter.splice_before_lt_after _).le
  have hconf := f.kept hl (r := r) (by rw [hr.2.1]; exact Interior.time_mono h₂)
    ((Interior.time_mono hl₂).trans (f.le_end hj)) ht
  have hw : r.start ∈ p.core.sites := by
    rw [← site_initial hr.1]
    exact hconf r.first ⟨hr.1.1,le_rfl,hr.1.2.2.1⟩
  have ho := hi.2.2.2 k n hn (by omega) r hr.1 hl₁ hl₃ (.inl hw)
  obtain ⟨hpos,hub⟩ := f.span n hn
  have hp := div_nonneg (mul_nonneg f.hc.le (abs_nonneg (r.displacement:ℝ))) hpos.le
  have hle : (n:ℝ) ≤ ((j-m:ℕ):ℝ)+2 := by
    exact_mod_cast (show n ≤ j-m+2 by unfold n k; omega)
  have hL : 0 ≤ p.b.L := by linarith [f.hL]
  unfold charge
  linarith only [hp,ho,mul_le_mul_of_nonneg_left
    (hub.trans (mul_le_mul_of_nonneg_right hle f.hB.le)) hL]

lemma Samples.hit_point (hs : p.Samples U)
    {b : p.Idx} {q : ℝ × Tag} (hq : q ∈ U b)
    {k : Layer} (hk : IsLayer none k) (ht : time k = q.1) {i : ℤ}
    (hi : |(i:ℝ)-q.2.1| ≤ 1) : p.point b.1 b.2.1 k i := by
  obtain ⟨ht',hx,_⟩ := (hs b).2 q hq
  refine ⟨hk,ht.symm ▸ (show q.1 ∈ Icc (p.region b).lo (p.region b).hi from
    ⟨ht'.1.le,ht'.2.le⟩),?_⟩
  change |(i:ℝ)-p.x b.2.1| ≤ p.Dbox*p.w+1
  change |(q.2.1:ℝ)-p.x b.2.1| ≤ p.Dbox*p.w+0 at hx
  linarith only [hx,hi,abs_sub_le (i:ℝ) q.2.1 (p.x b.2.1)]

lemma Fit.leave (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) (hi : p.input c X.1)
    (ha : Adds (p.changes l u U) X Y)
    (hj : j < p.K) (q : ℝ × Tag) (hq : q ∈ p.changes l u U)
    (h₁ : p.a+j*p.s ≤ q.1) (h₂ : q.1 < p.a+j*p.s+p.s) (i : ℤ)
    (he : |(i:ℝ)-q.2.1| ≤ 1) :
    p.Leg l δ Y (after q.1) i (before (p.a+j*p.s+p.s)) (p.port l (j+1))
      (p.b.L*p.S.B p.s) := by
  have hg := f.grid hl hj
  have hh := (hs.within f.hs hj hg h₁ h₂.le).mp hq
  have hp := hs.hit_point hh (k := after q.1) (.inr (.inl rfl)) rfl he
  have hr := (hi.2.2.1 j hj _ hg _ i hp _ (f.ends hl j).2).2
  rw [face_succ] at hr
  exact f.lift hl hs ha (j := j) h₁ le_rfl hr

lemma Fit.box_lower (f : p.Fit c C δ) (hl : p.Admits l) (hj : j < p.K)
    (hs : p.Samples U) (hx : p.Single U X) (ha : Adds (p.changes l u U) X Y)
    (q : ℝ × Tag) (hq : q ∈ p.changes l u U) (q' : ℝ × Tag) (hq' : q' ∈ p.changes l u U)
    (h₁ : p.a+j*p.s ≤ q.1) (h₂ : q.1 ≤ q'.1) (h₃ : q'.1 < p.a+j*p.s+p.s)
    (r : History) (hr : r.Across Y.1 none (before q.1) (after q'.1))
    (he : r.start = q.2.1) (he' : |(r.finish:ℝ)-q'.2.1| ≤ 1) :
    -(p.b.R (p.selected l u j)*p.S.B p.s) ≤ cost p.v r := by
  have hg := f.grid hl hj
  obtain ⟨Z,hz,_,hz'⟩ := hx (p.chosen l u j hj hg)
  have h := (hs.panel f.hs hj hg ha hz (a := before q.1) (b := after q'.1) h₁ h₃.le r).mp hr
  apply hz' r h.1
  · rw [hr.2.1,he]
    exact hs.hit_point ((hs.within f.hs hj hg h₁ (h₂.trans h₃.le)).mp hq)
      (.inl rfl) rfl (by simp)
  · rw [hr.2.2]
    exact hs.hit_point ((hs.within f.hs hj hg (h₁.trans h₂) h₃.le).mp hq')
      (.inr (.inl rfl)) rfl he'

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
