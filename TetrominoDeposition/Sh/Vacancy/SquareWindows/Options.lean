/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Splice
public import TetrominoDeposition.Sh.VacancyLaws.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {J : Bool} {x y : ℤ} {v e : ℝ}

/-- The option is specified in coordinates relative to the cut. The reward e
is for the launch alone. The shift earns nothing. -/
def Step (x y : ℤ) (e : ℝ) : Prop :=
  ∃ (j : Option ℤ) (sh : Bool) (m : ℤ),
    (j = none ∨ j = some 0 ∨ j = some 1) ∧
    (if j = some x then |m-x| ≤ 1 else m = x) ∧
    y = (if sh then m-1 else m) ∧ e = (if j = some x then 1 else 0)

lemma idle (x : ℤ) : Step x x 0 := ⟨none,false,x,Or.inl rfl,by simp⟩
lemma slideLeft (x : ℤ) : Step x (x-1) 0 := ⟨none,true,x,Or.inl rfl,by simp⟩

lemma launched (hx : x = 0 ∨ x = 1) {m : ℤ} (hm : |m-x| ≤ 1)
    (hy : y = m ∨ y = m-1) : Step x y 1 := by
  have h₀ : some x = none ∨ some x = some 0 ∨ some x = some 1 := by
    rcases hx with rfl|rfl <;> simp
  rcases hy with e|e <;> subst y
  · exact ⟨some x,false,m,h₀,by simp [hm]⟩
  exact ⟨some x,true,m,h₀,by simp [hm]⟩

def Split (s : Trial) (J : Bool) (x y : ℤ) (v : ℝ) : Prop :=
  ∃ p q r, path s.n (pre s.T) (cut s) p ∧ path s.n (cut s) (post 0) q ∧
    fromList (s.cls J) p r ∧ p.finish = s.o.2 + x ∧ q.start = s.o.2 + y ∧
    v = r + pay q

/-- Copy the two inner path pieces and optimize the two exterior ones.
The intermediate site need not be a winner of either label test. -/
lemma Link.send (d : Link s t V L a h) (hs : Step x y e)
    (hv : Split s J x y v) (hl : s.best J - 5*L ≤ v + e) :
    ∃ v', Split t J x y v' ∧ v + a J + h ≤ v' := by
  obtain ⟨j,sh,m,hj,hm,hy,rfl⟩ := hs
  obtain ⟨p,q,r,hp,hq,hr,hx,hy',rfl⟩ := hv
  have ho : some (j,sh) ∈ Exchange.sixOptions := ⟨j,sh,rfl,hj⟩
  have run : s.Runs (some (j,sh)) J p (s.o.2 + m) q
      (r + pay q + if j = some x then 1 else 0) := by
    refine ⟨hp,hq,r,j,sh,rfl,hr,?_⟩
    simp only [hx,add_sub_cancel_left,hy',hy]
    refine ⟨?_,?_,by ring⟩
    · simpa only [add_sub_add_left_eq_sub,add_right_inj] using hm
    split <;> omega
  obtain ⟨h₁,h₂,r₁,_,r₂⟩ := d.catchS _ ho J p _ q _ run hl
  obtain ⟨p',r',hp',hr',hx',le₁⟩ := d.prefix hp hr h₁ r₁
  obtain ⟨q',hq',hy'',le₂⟩ := d.suffix hq h₂ r₂
  unfold dz at hx' hy''
  exact ⟨_,⟨p',q',r',hp',hq',hr',by omega,by omega,rfl⟩,by linarith⟩

lemma best_spec (hs : s.Valid) (J : Bool) :
    IsGreatest (totals s.n (s.cls J) (pre s.T) (post 0)) (s.best J) := by
  obtain ⟨m,hm⟩ := totals_max hs.1 (s.cls J) (full_span s.T)
  rw [Trial.best,maximum,hm.csSup_eq]
  exact hm

lemma Split.le (hv : Split s J x x v) (hs : s.Valid) : v ≤ s.best J := by
  obtain ⟨p,q,r,hp,hq,⟨i,hi,rfl⟩,hx,hy,rfl⟩ := hv
  exact (best_spec hs J).2 ⟨_,(glue hp hq (hx.trans hy.symm)).1,i,hi,by rw [pay_join,add_assoc]⟩

lemma best_split (hs : s.Valid) (J : Bool) : ∃ x, Split s J x x (s.best J) := by
  obtain ⟨p,hp,i,hi,e⟩ := (best_spec hs J).1
  have hc := Observe.face_span s.T s.o.1
  obtain ⟨hu,hw,hu',hu'',_⟩ := cut_path hp hc.1 hc.2
  refine ⟨p.site (cut s) - s.o.2,_,_,_,hu,hw,⟨i,hu''.trans hi,rfl⟩,?_,?_,?_⟩
  · rw [hu']; abel
  · change p.site (cut s) = _
    abel
  rw [e,pay_split hp (on_path hp hc.1 hc.2),add_assoc]

lemma Link.best_le (d : Link s t V L a h) (hL : 1 ≤ L) (J : Bool) :
    s.best J + a J + h ≤ t.best J := by
  obtain ⟨x,hx⟩ := best_split d.left J
  obtain ⟨v,hv,le⟩ := d.send (idle x) hx (by linarith)
  exact le.trans (hv.le d.right)

lemma Link.best_eq (d : Link s t V L a h) (hL : 1 ≤ L) (J : Bool) :
    t.best J = s.best J + a J + h := by
  have le := d.symm.best_le hL J
  rw [Pi.neg_apply] at le
  linarith [d.best_le hL J]

end TetrominoDeposition.Sh.Vacancy.SquareWindows
