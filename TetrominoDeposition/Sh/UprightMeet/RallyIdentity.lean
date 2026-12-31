/-
Le Chen. I10i, P:sh-bar-count V.4. Two meetings identify all three maxima. Book, Chapters
16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.RallyRoute
public import TetrominoDeposition.Shells.Selected.RallyMeet
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab splice_outer splice_two)

open CuttingPlanarity (cutting)
open Selected.Rally (whole within Twice centre_inside)

variable {X : AxisZ} {T h b : ℝ} {m n : ℕ}
  {site : Fin m → ℤ} {r : Fin m → ℝ} {p q : History} {x y : ℤ}

lemma score_identity (hT : 0 < T) (hp : Chosen T site r true X p)
    (hx : p.start = x) (hy : p.site (centre T) = y) : ScoreIdentity T X x y := by
  have h := cutting X
  have hp' := whole.mp hp.1.1
  have hc : centre T ∈ Icc (before 0) (after T) := centre_inside hT
  have ha : IsLayer none (centre T) := .inl rfl
  have hw := within hp' hc.1 le_rfl hc.2
  obtain ⟨hl,hls,hlf,hr,hrs,_⟩ := splice_outer h hp' ha ha hw
  have hscore := (pay_split hp'.1 (centre T)).symm
  refine ⟨pay (p.restrict p.first (centre T)),pay (p.restrict (centre T) p.last),
    ⟨⟨_,⟨hl,hls.trans hx,hlf.trans hy⟩,rfl⟩,?_⟩,⟨⟨_,hr,hrs.trans hy,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨q,⟨hq,hi,hj⟩,rfl⟩
    obtain ⟨hz,_⟩ := splice_two h hq hr (hj.trans (hrs.trans hy).symm)
    have hm := chosen_max hp (whole.mpr hz) (hi.trans hx.symm)
    rw [pay_join] at hm
    linarith only [hm,hscore]
  · rintro _ ⟨q,hq,hi,rfl⟩
    obtain ⟨hz,_⟩ := splice_two h hl hq ((hlf.trans hy).trans hi.symm)
    have hm := chosen_max hp (whole.mpr hz) hls
    rw [pay_join] at hm
    linarith only [hm,hscore]
  · rw [hscore]
    refine ⟨⟨p,hp.1.1,hx,rfl⟩,?_⟩
    rintro _ ⟨q,hq,hi,rfl⟩
    exact chosen_max hp hq (hi.trans hx.symm)

lemma twice (hT : 0 < T) (hh : h ≤ 0.02*T) (hm : MeetsOften T h b site r X)
    (hp : Near X 0 T (Free site r) b p) (hq : Chosen T site r true X q) :
    Twice T p q := by
  have he := hm.2 p hp true q hq
  obtain ⟨a,⟨ha,ha'⟩,hpq⟩ :=
    he (0.40*T) (0.42*T) (by linarith) (by linarith) (by linarith)
  obtain ⟨d,⟨hd,hd'⟩,hpq'⟩ :=
    he (0.47*T) (0.49*T) (by linarith) (by linarith) (by linarith)
  have h₁ : time a < 0.45*T := by linarith
  have h₂ : 0.45*T < time d := by linarith
  exact ⟨a,d,hpq,hpq',Prod.Lex.le_iff.mpr (.inl ha),⟨Prod.Lex.le_iff.mpr (.inl h₁),
    Prod.Lex.le_iff.mpr (.inl h₂)⟩,Prod.Lex.le_iff.mpr (.inl hd')⟩

lemma twice_route (hT : 0 < T) (hp : slab 0 T X p)
    (hq : Chosen T site r true X q) (ht : Twice T p q) :
    Reroute T X p (q.site (centre T)) := by
  obtain ⟨_,_,ha,hb,hl,hc,hr⟩ := ht
  have hu : 0.49*T < T := by linarith
  exact route hp hq ha hb hl hc hr (Prod.Lex.le_iff.mpr (.inl hu))

lemma twice_chosen {other : Fin n → ℤ} {s : Fin n → ℝ}
    (hT : 0 < T) (hp : Chosen T other s true X p)
    (hq : Chosen T site r true X q) (ht : Twice T p q) :
    p.site (centre T) = q.site (centre T) := by
  obtain ⟨a,_,ha,_,_,hc,_⟩ := ht
  exact tail_eq hp hq ha (.inl rfl) ⟨hc.1,(centre_inside hT).2⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
