/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Crossings

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

open CuttingPlanarity
variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {p q : History} {J : Bool} {j : ℤ}

abbrev chosen (s : Trial) (j : ℤ) (J : Bool) (p : History) :=
  extreme (inserted s j) (s.cls J) (pre s.T) (post 0) true p

lemma chosen_le (hs : s.Valid) (hq : s.Quiet) (hp : chosen s j J p)
    {x y : ℤ} (hc : Cross s j J x y (opt s j J)) :
    x ≤ p.site (lo s) - s.o.2 ∧ y ≤ p.site (hi s) - s.o.2 := by
  obtain ⟨q,hq',hv,hx,hy⟩ := hc
  have h := hp.2 q ⟨hq',_,hv,opt_spec hs hq j J⟩
  have h₁ : q.site (lo s) ≤ p.site (lo s) :=
    h _ (on_path hp.1.1 (pre_layer _ _) ⟨start_lo s,(lo_hi s).trans (hi_stop s)⟩)
  have h₂ : q.site (hi s) ≤ p.site (hi s) :=
    h _ (on_path hp.1.1 (post_layer _ _) ⟨(start_lo s).trans (lo_hi s),hi_stop s⟩)
  constructor <;> omega

lemma chosen_cross (hp : chosen s j J p) :
    Cross s j J (p.site (lo s) - s.o.2) (p.site (hi s) - s.o.2) (opt s j J) := by
  obtain ⟨v,hv,he⟩ := hp.1.2
  have eq : opt s j J = v := he.csSup_eq
  exact ⟨p,hp.1.1,eq.symm ▸ hv,by omega,by omega⟩

lemma Link.sites (d : Link s t V L a h) (hL : 1 ≤ L)
    (hs : s.Quiet) (ht : t.Quiet) (hj : j = 0 ∨ j = 1)
    (hp : chosen s j J p) (hq : chosen t j J q) :
    p.site (lo s) - s.o.2 = q.site (lo t) - t.o.2 ∧
    p.site (hi s) - s.o.2 = q.site (hi t) - t.o.2 := by
  obtain ⟨al,ah⟩ := chosen_le d.right ht hq (d.cross hL hs ht hj (chosen_cross hp))
  obtain ⟨bl,bh⟩ := chosen_le d.left hs hp (d.symm.cross hL ht hs hj (chosen_cross hq))
  exact ⟨le_antisymm al bl,le_antisymm ah bh⟩

lemma Link.test (d : Link s t V L a h) (hL : 1 ≤ L) (e : s.Quiet → t.Quiet)
    (hj : j = 0 ∨ j = 1) (hs : Vacancy.test s.n s.T s.A s.B s.o (s.o.2+j)) :
    Vacancy.test t.n t.T t.A t.B t.o (t.o.2+j) := by
  obtain ⟨_,hq,p,q,⟨hp,hq'⟩,hm⟩ := hs
  have ht := e hq
  have hg := good_ins d.right ht j
  obtain ⟨p',hp'⟩ := extreme_exists hg (full_span t.T) true t.A
  obtain ⟨q',hq''⟩ := extreme_exists hg (full_span t.T) true t.B
  obtain ⟨pl,ph⟩ := d.sites (J := true) hL hq ht hj hp hp'
  obtain ⟨ql,qh⟩ := d.sites (J := false) hL hq ht hj hq' hq''
  refine ⟨d.right.2.2,ht,p',q',⟨hp',hq''⟩,?_⟩
  change p.site (lo s) = s.o.2 ∧ q.site (lo s) = s.o.2+1 ∧ p.site (hi s) = q.site (hi s) at hm
  change p'.site (lo t) = t.o.2 ∧ q'.site (lo t) = t.o.2+1 ∧ p'.site (hi t) = q'.site (hi t)
  exact ⟨by omega,by omega,by omega⟩

lemma Link.meeting_eq (d : Link s t V L a h) (hL : 1 ≤ L) (e : s.Quiet ↔ t.Quiet) :
    Y s.n s.T s.A s.B s.o = Y t.n t.T t.A t.B t.o := by
  have he (j : ℤ) (hj : j = 0 ∨ j = 1) :
      Vacancy.test s.n s.T s.A s.B s.o (s.o.2+j) ↔
      Vacancy.test t.n t.T t.A t.B t.o (t.o.2+j) :=
    ⟨d.test hL e.mp hj,d.symm.test hL e.mpr hj⟩
  have h₀ := he 0 (Or.inl rfl)
  rw [add_zero,add_zero] at h₀
  rw [Y,Y,if_congr h₀ rfl rfl,if_congr (he 1 (Or.inr rfl)) rfl rfl]

end TetrominoDeposition.Sh.Vacancy.SquareWindows
