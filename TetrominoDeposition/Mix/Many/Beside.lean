/-
Le Chen. Proof of L:mix-many, fourth part: a failure at the radius r
survives new clocks in the cylinder of a much smaller radius. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutRejoin
public import TetrominoDeposition.Exchange.OptionsPassTarget
import TetrominoDeposition.Exchange.OptionsVisible
import TetrominoDeposition.Exchange.OptionsBeside
import TetrominoDeposition.Exchange.OptionsChild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix.Many

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count

variable {N : ℝ} {Y Y' : AxisZ} {f : Rewards} {j : Bool} {p q : History}

/-- The two new paths of `KeepsSide` in one form. The first has the old sites up to u - 15r, the
second from u + 9r on. Everywhere else each is at an old site, at a site of the witness or near y. -/
lemma two_sides {r w b D C u h : ℝ} {y : ℤ} {o : Bool → History} (hr : 0 < r)
    (hk : KeepsSide N r w b D C u y f o Y' j h q) :
    (∃ q', Contender (whole N Y') (price f j) (h + C*b) q' ∧
      (∀ c, q.On none c → c ≤ before (u-15*r) → q'.site c = q.site c) ∧
      ∀ c, q.On none c → q'.site c = q.site c ∨ q'.site c = (o j).site c ∨
        |(q'.site c:ℝ)-y| ≤ C*w) ∧
    ∃ q', Contender (whole N Y') (price f j) (h + C*b) q' ∧
      (∀ c, q.On none c → after (u+9*r) ≤ c → q'.site c = q.site c) ∧
      ∀ c, q.On none c → q'.site c = q.site c ∨ q'.site c = (o j).site c ∨
        |(q'.site c:ℝ)-y| ≤ C*w := by
  by_cases he : ∃ c, Enters r w D u y q c
  swap
  · have h1 := hk.2 fun c hc => he ⟨c,hc⟩
    exact ⟨⟨q,h1,fun _ _ _ => rfl,fun _ _ => .inl rfl⟩,q,h1,fun _ _ _ => rfl,fun _ _ => .inl rfl⟩
  obtain ⟨⟨q₁,h1,k1⟩,q₂,h2,k2⟩ := hk.1 he
  refine ⟨⟨q₁,h1,fun c hc hle => (k1 c hc).1 fun c' hc' hn => ?_,fun c hc => ?_⟩,
    q₂,h2,fun c hc hle => (k2 c hc).1 fun c' hc' hn => ?_,fun c hc => ?_⟩
  · have a1 : time c' ≤ u-15*r := Interior.time_mono (hc'.trans hle)
    linarith [(abs_le.mp hn.2.2.1).1]
  · by_cases hn : ∃ c' ≤ c, Enters r w D u y q c'
    · rcases le_total c (leaveLayer u r) with hc' | hc'
      · exact .inr (.inr ((k1 c hc).2.1 hn hc'))
      · exact .inr (.inl ((k1 c hc).2.2 hc'))
    · exact .inl ((k1 c hc).1 fun c' hc' h' => hn ⟨c',hc',h'⟩)
  · have a1 : u+9*r ≤ time c' := Interior.time_mono (hle.trans hc')
    linarith [(abs_le.mp hn.2.2.1).2]
  · by_cases hn : ∃ c', c ≤ c' ∧ Enters r w D u y q c'
    · rcases le_total (entryLayer u r) c with hc' | hc'
      · exact .inr (.inr ((k2 c hc).2.1 hn hc'))
      · exact .inr (.inl ((k2 c hc).2.2 hc'))
    · exact .inl ((k2 c hc).1 fun c' hc' h' => hn ⟨c',hc',h'⟩)

/-- One pair of new paths which keeps the old sites on J, where the old pair fails. -/
lemma fail_on {a t y V w h l e : ℝ} {g : ℤ → ℤ → WithBot ℝ} {p' q' : History} {J : Set Layer}
    (hy : Cutting Y') (hf : FiniteSearch Y') (h0 : 0 ≤ a) (h1 : a+t ≤ N) (ht : a ≤ a+t)
    (hV : w ≤ V) (hg : PricesAt N a t Y' f j g) (hwp : whole N Y p) (hwq : whole N Y q)
    (cp : Contender (whole N Y') (price f j) e p') (cq : Contender (whole N Y') (price f j) e q')
    (tp : StaysIn a t y w p') (tq : StaysIn a t y w q')
    (kp : ∀ c ∈ J, p.On none c → p'.site c = p.site c)
    (kq : ∀ c ∈ J, q.On none c → q'.site c = q.site c)
    (hJ : (∃ x z : ℝ, a ≤ x ∧ z ≤ a+t ∧ l ≤ z-x ∧ (∀ c, time c ∈ Ioo x z → c ∈ J) ∧
        ∀ c, time c ∈ Ioo x z → ¬ p.MeetsAt q none c) ∨
      ∃ c ∈ J, p.On none c ∧ q.On none c ∧ time c ∈ Icc a (a+t) ∧
        h < |(p.site c:ℝ) - q.site c|) :
    PriceFail a t y V w e h l (pairPrice g) Y' := by
  have onw {Z Z' : AxisZ} {p p' : History} (hp : whole N Z p) (hp' : whole N Z' p') (c : Layer) :
      p.On none c ↔ p'.On none c := (whole_on hp).trans (whole_on hp').symm
  obtain ⟨P,hP,nP,oP⟩ := cylinder_piece hy hf h0 h1 ht hg hV cp tp
  obtain ⟨Q,hQ,nQ,oQ⟩ := cylinder_piece hy hf h0 h1 ht hg hV cq tq
  have wp := Visible.path cp
  have wq := Visible.path cq
  refine ⟨P,Q,hP,hQ,?_⟩
  rintro ⟨hc,hm⟩
  rcases hJ with ⟨x,z,hx,hz,hxz,hin,hno⟩ | ⟨c,hcJ,op,oq,hct,hd⟩
  · obtain ⟨c,hct,o1,o2,he⟩ := hm x z hx hz hxz
    obtain ⟨-,o1,e1⟩ := oP c o1
    obtain ⟨-,o2,e2⟩ := oQ c o2
    have o1 := (onw hwp wp c).mpr o1
    have o2 := (onw hwq wq c).mpr o2
    refine hno c hct ⟨o1,o2,?_⟩
    rw [← kp c (hin c hct) o1,← kq c (hin c hct) o2,← e1,← e2,he]
  · have r1 := nP c op.1 hct
    have r2 := nQ c op.1 hct
    have := hc c r1 r2
    rw [(oP c r1).2.2,(oQ c r2).2.2,kp c hcJ op,kq c hcJ oq] at this
    exact absurd hd (not_lt.mpr this)

/-- A failure beside [lo,hi], with new paths that keep either side: `childSupply` in this form. -/
theorem fail_beside {a t y V w h l e lo hi : ℝ} {g : ℤ → ℤ → WithBot ℝ} {p₁ p₂ q₁ q₂ : History}
    (hy : Cutting Y') (hf : FiniteSearch Y') (h0 : 0 ≤ a) (h1 : a+t ≤ N) (ht : a ≤ a+t)
    (hlh : lo ≤ hi) (hV : w ≤ V) (hl : 0 < l) (hg : PricesAt N a t Y' f j g) (hwp : whole N Y p)
    (hwq : whole N Y q)
    (cp₁ : Contender (whole N Y') (price f j) e p₁) (cp₂ : Contender (whole N Y') (price f j) e p₂)
    (cq₁ : Contender (whole N Y') (price f j) e q₁) (cq₂ : Contender (whole N Y') (price f j) e q₂)
    (tp₁ : StaysIn a t y w p₁) (tp₂ : StaysIn a t y w p₂)
    (tq₁ : StaysIn a t y w q₁) (tq₂ : StaysIn a t y w q₂)
    (kp₁ : ∀ c, p.On none c → c ≤ before lo → p₁.site c = p.site c)
    (kq₁ : ∀ c, q.On none c → c ≤ before lo → q₁.site c = q.site c)
    (kp₂ : ∀ c, p.On none c → after hi ≤ c → p₂.site c = p.site c)
    (kq₂ : ∀ c, q.On none c → after hi ≤ c → q₂.site c = q.site c)
    (hfail : FailsBeside a t lo hi h l p q) :
    PriceFail a t y V w e h l (pairPrice g) Y' := by
  have left := fail_on (J := Iic (before lo)) (h := h) (l := l) hy hf h0 h1 ht hV hg hwp hwq cp₁ cq₁
    tp₁ tq₁ (fun c hc o => kp₁ c o hc) (fun c hc o => kq₁ c o hc)
  have right := fail_on (J := Ici (after hi)) (h := h) (l := l) hy hf h0 h1 ht hV hg hwp hwq cp₂ cq₂
    tp₂ tq₂ (fun c hc o => kp₂ c o hc) (fun c hc o => kq₂ c o hc)
  rcases hfail with ⟨x,z,hx,hz,hxz,hno⟩ | ⟨c,op,oq,hct,hc | hc,hd⟩
  · rcases le_total (x+l) lo with hside | hside
    · refine left (.inl ⟨x,x+l,hx,by linarith,by linarith,fun c hc => ?_,
        fun c hc => hno c ⟨hc.1,by linarith [hc.2]⟩⟩)
      exact Prod.Lex.le_iff.mpr (.inl (show time c < lo from hc.2.trans_le hside))
    · refine right (.inl ⟨z-l,z,by linarith,hz,by linarith,fun c hc => ?_,
        fun c hc => hno c ⟨by linarith [hc.1],hc.2⟩⟩)
      exact Prod.Lex.le_iff.mpr (.inl (show hi < time c by linarith [hc.1]))
  · exact left (.inr ⟨c,hc,op,oq,hct,hd⟩)
  · exact right (.inr ⟨c,hc,op,oq,hct,hd⟩)

/-- The failure at the radius r about the time t and the site z: two paths of one class, of slack at
most ξ b, which stay within D₀ w through the time 8r. They do not meet in an interval of length
r/16, or are more than s w/10 apart at a layer near t. -/
def FailsNear (N r w b D₀ ξ s t : ℝ) (z : ℤ) (f : Rewards) (Y : AxisZ) : Prop :=
  ∃ (i : Bool) (p q : History) (e : ℝ), e ≤ ξ*b ∧
    Contender (whole N Y) (price f i) e p ∧ Contender (whole N Y) (price f i) e q ∧
    (∀ c, p.On none c → |time c - t| ≤ 8*r → |(p.site c:ℝ)-z| ≤ D₀*w) ∧
    (∀ c, q.On none c → |time c - t| ≤ 8*r → |(q.site c:ℝ)-z| ≤ D₀*w) ∧
    ((∃ x : ℝ, t-5*r ≤ x ∧ x+r/16 ≤ t+5*r ∧
        ∀ c, time c ∈ Ioo x (x+r/16) → ¬ p.MeetsAt q none c) ∨
      ∃ c, p.On none c ∧ q.On none c ∧ |time c - t| ≤ r ∧ s*w/10 < |(p.site c:ℝ) - q.site c|)

/-- **A failure at r is seen after new clocks at r'.** The old field Y has a regular radius r, and
Y' has new clocks in the cylinder of r', so that every old path keeps either side. -/
theorem fail_seen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → AxisZ}
    {v r r' w w' b b' D₀ B B' C δ ξ s t u u' : ℝ} {z y y' : ℤ} {o : Bool → History}
    (hr' : 0 < r') (hw' : 1 ≤ w') (hb : 0 < b) (hD₀ : 1 ≤ D₀) (hs : 0 < s) (hξ1 : ξ ≤ 1)
    (hC : 0 ≤ C) (hut : |u-t| ≤ r/8) (hut' : |u'-t| ≤ r'/8) (hyz : |(y:ℝ)-z| ≤ w)
    (hyz' : |(y':ℝ)-z| ≤ w') (z₁ : 1000*r' ≤ r) (z₂ : 24*r' ≤ δ*r) (z₃ : (C+2)*w' ≤ w)
    (z₄ : C*b' ≤ ξ*b) (h0 : 0 ≤ u-6*r) (hN : u+6*r ≤ N) (hy : Cutting Y') (hf : FiniteSearch Y')
    (hR : RegularRadius P F v N r w b D₀ B B' (s/40) δ t u z y Y f o)
    (hk : ∀ i h q, Contender (whole N Y) (price f i) h q →
      KeepsSide N r' w' b' (cylinderRadius D₀ B) C u' y' f o Y' i h q)
    (ho : ∀ i, whole N Y (o i)) (hfail : FailsNear N r w b D₀ ξ s t z f Y) :
    ∃ i : Bool, ∀ g : ℤ → ℤ → WithBot ℝ, PricesAt N (u-6*r) (12*r) Y' f i g →
      PriceFail (u-6*r) (12*r) y (cylinderRadius D₀ B*w) ((cylinderRadius D₀ B-1)*w) (2*ξ*b)
        (s/20*w) (r/100) (pairPrice g) Y' := by
  obtain ⟨i,p,q,e,he,cp,cq,sp,sq,hfail⟩ := hfail
  refine ⟨i,fun g hg => ?_⟩
  set D := cylinderRadius D₀ B
  have hDB : B+4 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDD : D₀+4 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 < r := by linarith
  have hw : 1 ≤ w := by nlinarith
  obtain ⟨a1,a2⟩ := abs_le.mp hut
  obtain ⟨a3,a4⟩ := abs_le.mp hut'
  have heb : e ≤ b := by nlinarith
  have wp := Visible.path cp
  have wq := Visible.path cq
  have box {c : Layer} (hc : time c ∈ Icc (u-6*r) (u-6*r+12*r)) : |time c - t| ≤ 13/2*r :=
    abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have moves {p : History} (cp : Contender (whole N Y) (price f i) e p)
      (sp : ∀ c, p.On none c → |time c - t| ≤ 8*r → |(p.site c:ℝ)-z| ≤ D₀*w) :
      Moves (u-6*r) (12*r) (u'+9*r'-(u'-15*r')) (s/40*w) p := by
    intro c d hc hd hcd tc td hl
    rw [abs_sub_comm]
    refine hR.motion i p (Visible.slack_mono cp heb) sp c d hc hd (box tc) (box td) ?_
    have := Interior.time_mono hcd
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith
  have stay {p p' : History} (wp : whole N Y p) {e' : ℝ}
      (cp' : Contender (whole N Y') (price f i) e' p')
      (sp : ∀ c, p.On none c → |time c - t| ≤ 8*r → |(p.site c:ℝ)-z| ≤ D₀*w)
      (k : ∀ c, p.On none c → p'.site c = p.site c ∨ p'.site c = (o i).site c ∨
        |(p'.site c:ℝ)-y'| ≤ C*w') :
      StaysIn (u-6*r) (12*r) y ((D-1)*w) p' := by
    intro c hc ht
    have hon := (whole_on wp).mpr ((whole_on (Visible.path cp')).mp hc)
    have hct := box ht
    have h1 : |(p'.site c:ℝ)-z| ≤ (D-2)*w := by
      rcases k c hon with k | k | k
      · rw [k]
        exact (sp c hon (hct.trans (by linarith))).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      · rw [k]
        exact (hR.sites i c ((whole_on (ho i)).mpr ((whole_on wp).mp hon))
          (hct.trans (by linarith))).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      · have h2 := abs_sub_le (p'.site c:ℝ) y' z
        have h3 : 1*w ≤ (D-2)*w := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
    change |(p'.site c:ℝ)-y| ≤ (D-1)*w
    have h2 := abs_sub_le (p'.site c:ℝ) z y
    rw [abs_sub_comm (z:ℝ)] at h2
    linarith
  have beside : FailsBeside (u-6*r) (12*r) (u'-15*r') (u'+9*r') (s/20*w) (r/100) p q := by
    refine besideSupply Y N (u-6*r) (12*r) (u'-15*r') (u'+9*r') (r/16) (s*w/10) (s/20*w) (r/100)
      (s/40*w) p q wp wq h0 (by linarith) (by linarith) (by linarith) (by linarith) (moves cp sp)
      (moves cq sq) (by positivity) (by linarith) (by linarith) ?_
    rcases hfail with ⟨x,h1,h2,h3⟩ | ⟨c,h1,h2,h3,h4⟩
    · exact .inl ⟨x,by linarith,by linarith,h3⟩
    · obtain ⟨h5,h6⟩ := abs_le.mp h3
      exact .inr ⟨c,h1,h2,⟨by linarith,by linarith⟩,h4⟩
  obtain ⟨⟨p₁,cp₁,kp₁,np₁⟩,p₂,cp₂,kp₂,np₂⟩ := two_sides hr' (hk i e p cp)
  obtain ⟨⟨q₁,cq₁,kq₁,nq₁⟩,q₂,cq₂,kq₂,nq₂⟩ := two_sides hr' (hk i e q cq)
  have hee : e + C*b' ≤ 2*ξ*b := by linarith
  exact fail_beside hy hf h0 (by linarith) (by linarith) (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity) hg wp wq
    (Visible.slack_mono cp₁ hee) (Visible.slack_mono cp₂ hee) (Visible.slack_mono cq₁ hee)
    (Visible.slack_mono cq₂ hee) (stay wp cp₁ sp np₁) (stay wp cp₂ sp np₂) (stay wq cq₁ sq nq₁)
    (stay wq cq₂ sq nq₂) kp₁ kq₁ kp₂ kq₂ beside

end TetrominoDeposition.Mix.Many
