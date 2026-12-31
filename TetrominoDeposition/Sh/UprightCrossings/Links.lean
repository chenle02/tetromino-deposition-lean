/-
Le Chen. T:sh-order, I13e–g. D2. The two ordinary links and the confined return. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Links.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Minimum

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

def Leg (p : Panels) (l : Datum) (δ : ℝ) (Y : Clock) (a : Layer) (i : ℤ)
    (b : Layer) (k : ℤ) (L : ℝ) : Prop :=
  ∃ h : History, h.Across Y.1 none a b ∧ h.start = i ∧ h.finish = k ∧
    p.tube l (δ/10) h ∧ cost p.v h ≤ L

lemma Leg.append {a b d : Layer} {i k m : ℤ} {L M : ℝ}
    (h : p.Leg l δ Y a i b k L) (h' : p.Leg l δ Y b k d m M) :
    p.Leg l δ Y a i d m (L+M) := by
  obtain ⟨r,hr,hs,hf,ht,hl⟩ := h
  obtain ⟨w,hw,hs',hf',ht',hl'⟩ := h'
  obtain ⟨ha,hb,hc,hd⟩ := combine p.v hr hw (hf.trans hs'.symm) ht ht'
  exact ⟨_,ha,hs,hb.trans hf',hc,hd.trans_le (add_le_add hl hl')⟩

lemma Fit.lift (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) (ha : Adds (p.changes l u U) X Y)
    {a b : Layer} {i k : ℤ} (h₁ : p.face j ≤ time a) (h₂ : time b ≤ p.face j+p.s)
    (h : p.link X.1 (p.nearest l j) a i b k) :
    p.Leg l δ Y a i b k (p.b.L*p.S.B p.s) := by
  obtain ⟨r,hr,hx,hy,ht,hc⟩ := h
  obtain ⟨w,hw,hx',hy',hc',ht'⟩ := retain (hs.fin l u) ha hr p.v
  refine ⟨w,hw,hx'.trans hx,hy'.trans hy,?_,hc'.trans hc⟩
  apply f.tube hl (j := j) (w := p.b.L*p.w)
  · rwa [hw.2.1]
  · rwa [hw.2.2]
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith [f.hbox]))
      (by linarith [f.hw])
  · intro t h
    have h' : t ∈ Icc a b := ⟨hw.2.1.symm.trans_le h.2.1,h.2.2.trans_eq hw.2.2⟩
    rw [ht' t h.1 h']
    exact ht t ⟨h.1,hr.2.1.trans_le h'.1,h'.2.trans_eq hr.2.2.symm⟩

lemma Fit.middle (f : p.Fit c C δ) (hl : p.Admits l) (hj : j < p.K)
    (hs : p.Samples U) (hx : p.Single U X) (ha : Adds (p.changes l u U) X Y) :
    let i := p.nearest l j
    let a := before (p.face j+3*p.s/8)
    let b := before (p.face j+5*p.s/8)
    p.Leg l δ Y a (p.x i) b (p.x i) (-(p.b.H (p.selected l u j)*p.S.B p.s)) := by
  let b := p.chosen l u j hj (f.grid hl hj)
  obtain ⟨Z,hz,⟨r,hr,hx',hy',ht,hc⟩,_⟩ := hx b
  have h₁ : p.face j ≤ time (before (p.region b).lo) := by
    change p.face j ≤ p.face j+3*p.s/8
    linarith [f.hs]
  have h₂ : time (before (p.region b).hi) ≤ p.face j+p.s := by
    change p.face j+5*p.s/8 ≤ p.face j+p.s
    linarith [f.hs]
  refine ⟨r,(hs.panel f.hs hj (f.grid hl hj) ha hz h₁ h₂ r).mpr hr,hx',hy',?_,hc⟩
  apply f.tube hl (j := j) (w := p.Dbox*p.w+0) _ _ _ ht
  · rwa [hr.2.1]
  · rwa [hr.2.2]
  · have h := mul_nonneg (show 0 ≤ p.b.L by linarith [f.hL]) (show 0 ≤ p.w by linarith [f.hw])
    linarith

lemma Fit.cross (f : p.Fit c C δ) (hl : p.Admits l) (hj : j < p.K)
    (hs : p.Samples U) (hx : p.Single U X) (hi : p.input c X.1)
    (ha : Adds (p.changes l u U) X Y) :
    p.Leg l δ Y (before (p.face j)) (p.port l j)
      (before (p.face (j+1))) (p.port l (j+1))
      (-((p.b.H (p.selected l u j)-2*p.b.L)*p.S.B p.s)) := by
  let i := p.nearest l j
  have point : ∀ t ∈ Icc (p.face j+3*p.s/8) (p.face j+5*p.s/8),
      p.point j i (before t) (p.x i) := by
    intro t ht
    refine ⟨.inl rfl,ht,?_⟩
    change |(p.x i:ℝ)-p.x i| ≤ p.Dbox*p.w+1
    rw [sub_self,abs_zero]
    nlinarith [f.hbox,f.hw]
  have h₁ : p.face j+3*p.s/8 ≤ p.face j+5*p.s/8 := by linarith [f.hs]
  have hd := hi.2.2.1 j hj i (f.grid hl hj)
  obtain ⟨ha₁,ha₂⟩ := f.ends hl j
  have ha' := f.lift hl hs ha (j := j) (a := before (p.face j))
    (b := before (p.face j+3*p.s/8)) le_rfl
    (show p.face j+3*p.s/8 ≤ p.face j+p.s by linarith [f.hs])
    (hd _ _ (point _ ⟨le_rfl,h₁⟩) _ ha₁).1
  have hb' := f.lift hl hs ha (j := j) (a := before (p.face j+5*p.s/8))
    (b := before (p.face (j+1)))
    (show p.face j ≤ p.face j+5*p.s/8 by linarith [f.hs])
    (face_succ p j).le (hd _ _ (point _ ⟨h₁,le_rfl⟩) _ ha₂).2
  convert (ha'.append (f.middle hl hj hs hx ha)).append hb' using 1
  ring

lemma Fit.forward (f : p.Fit c C δ) (hl : p.Admits l)
    (hs : p.Samples U) (hx : p.Single U X) (hi : p.input c X.1)
    (ha : Adds (p.changes l u U) X Y) (hj : j < p.K) {x : ℝ}
    (hm : p.minimum δ l Y.1 j x) : ∃ r, p.Path δ l Y.1 (j+1) r ∧
      cost p.v r ≤ x - (p.b.H (p.selected l u j)-2*p.b.L)*p.S.B p.s := by
  obtain ⟨r,hr,ha',hb',ht,rfl⟩ := hm.1
  obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄⟩ := f.cross hl hj hs hx hi ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := combine p.v hr hw (hb'.trans hw₁.symm) ht hw₃
  exact ⟨_,⟨h₁,ha',h₂.trans hw₂,h₃⟩,by rw [h₄,sub_eq_add_neg]; gcongr⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
