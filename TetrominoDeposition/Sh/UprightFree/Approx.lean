/-
Le Chen. I11b, P:sh-bar-count A2. Padding on deterministic cuts. Book, Chapter 20. The
two payments of an upright bar are retained even if the given history has zero duration.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Events
public import TetrominoDeposition.Sh.Bar
public import TetrominoDeposition.Shells.Free.WordCuts
public import TetrominoDeposition.Shells.Free.WordPad
public import TetrominoDeposition.Shells.CuttingPlanarity.SameTrace
public import TetrominoDeposition.Shells.Variables.ZeroActions

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

variable {S : Scales} {e : Time} {v s b : ℝ} {z i j : ℤ} {n : Counts} {p q : History}

/-- Convert the closed physical slab to the corresponding interval of layers. -/
lemma segment_iff :
    FreeSegment S e s z i j n p ↔ Free.Between S (-((e:ℝ)+s)) s z i j (Anchor.axis n) p := by
  have he : -((e:ℝ)+s)+s = -(e:ℝ) := by ring
  constructor
  · intro hp
    refine ⟨hp.1.1,(Selected.before_mono hp.2.1.2.1).trans (Variables.before_le _),?_,hp.2.2⟩
    rw [he]
    exact (Variables.le_after _).trans (Selected.after_mono hp.2.1.2.2)
  · rintro ⟨hp,ha,hb,ends⟩
    rw [he] at hb
    exact ⟨⟨hp,rfl,rfl⟩,⟨⟨hp.1,hp.2.1,hp.2.2.1,hb.trans (Anchor.post_zero e)⟩,
      Prod.Lex.monotone_fst _ _ ha,Prod.Lex.monotone_fst _ _ hb⟩,ends⟩

private lemma sum_filter (f : Decision → Bool) (l : List Decision)
    (h : ∀ d ∈ l, 0 ≤ Bar.actionReward d) :
    ((l.filter f).map Bar.actionReward).sum ≤ (l.map Bar.actionReward).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hi := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases hd : f d
    · simpa [hd] using hi.trans (le_add_of_nonneg_left (h d List.mem_cons_self))
    · simpa [hd] using add_le_add_right hi (Bar.actionReward d)

/-- Restriction removes only nonnegative payments. The trace recovers the
tagged stays as well as moves, so the restricted history is exactly p. -/
lemma padded_steps (hp : p.Valid (Anchor.axis n) none) {a c : Layer}
    (hq : path n a c q) (hl : a ≤ p.first) (hu : p.last ≤ c) (he : q.site = p.site) :
    p.steps = q.steps.filter (fun d => decide (p.first < d.post ∧ d.post ≤ p.last)) := by
  obtain ⟨hr,hs⟩ := (CuttingPlanarity.cutting _).1 q none hq.1 _ _ hp.1 hp.2.1
    ⟨hq.2.1.trans_le hl,hp.2.2.1,hu.trans_eq hq.2.2.symm⟩
  have eq : p = q.restrict p.first p.last :=
    CuttingPlanarity.same_trace ⟨hp,rfl,rfl⟩ hr fun x _ hx =>
      ((hs x hx).trans (congrFun he x)).symm
  exact congrArg History.steps eq

lemma pad_pay (hn : regular n) (hp : p.Valid (Anchor.axis n) none) {a c : Layer}
    (hq : path n a c q) (hl : a ≤ p.first) (hu : p.last ≤ c) (he : q.site = p.site)
    (hc : c ≤ Anchor.post 0) : pay p ≤ pay q := by
  have hspan : Anchor.Span a c :=
    ⟨hq.2.1 ▸ hq.1.1,hq.2.2 ▸ hq.1.2.1,hq.2.1.symm.trans_le
      (hq.1.2.2.1.trans_eq hq.2.2),hc⟩
  have h (d : Decision) (hd : d ∈ q.steps) : 0 ≤ Bar.actionReward d := by
    obtain ⟨_,_,_,_,_,hz⟩ := Anchor.step_info hn hspan hq hd
    have hm := (hq.1.2.2.2.2.1 d hd).1
    rw [Decision.Allowed,hz] at hm
    change d.move ∈ readers (Cell.cell true) at hm
    rw [Upright.same_read] at hm
    rw [Bar.actionReward,hz]
    change 0 ≤ Graphical.weight Upright.bar 0 d.move
    rw [Upright.data.2.2 _ hm]
    split <;> norm_num
  have hle : Bar.historyReward p ≤ Bar.historyReward q := by
    unfold Bar.historyReward
    rw [padded_steps hp hq hl hu he]
    exact sum_filter _ _ h
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (by norm_num : (0:ℝ) ≤ 4)

/-- All strictly beaten thresholds are beaten on two distinct grid cuts. -/
lemma approximate (hn : regular n) (hv : 0 ≤ v) (hs : 0 < s)
    (hp : FreeSegment S e s z i j n p) (h : b < centred v p) :
    SomeHit S v e s z i j b n := by
  let ε := (centred v p - b) / (2*v + 1)
  have hden : 0 < 2*v + 1 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hden
  have heq : ε * (2*v+1) = centred v p - b := div_mul_cancel₀ _ hden.ne'
  have h₀ := segment_iff.mp hp
  obtain ⟨l,hl,r,hr,hlt,h₁,h₂,hd⟩ :=
    Free.word_cuts hs h₀.2.1 h₀.1.2.2.1 h₀.2.2.1 hε
  obtain ⟨q,hq,hstart,hend,_,he⟩ :=
    Free.word_pad (Anchor.axis_regular hn) h₀.1 h₁ h₂ hlt
  have hur : r ≤ -(e:ℝ) := hr.1.2.trans_eq (by ring)
  have hw := pad_pay hn h₀.1 hq h₁ h₂ he ((Selected.after_mono hur).trans (Anchor.post_zero e))
  refine ⟨⟨l,hl⟩,⟨r,hr⟩,hlt,q,hq,hstart.symm ▸ hp.2.2.1,hend.symm ▸ hp.2.2.2,?_⟩
  have htime : q.duration ≤ p.duration + 2*ε := by
    rw [History.duration,hq.2.1,hq.2.2]
    exact hd
  unfold centred Upright.cost at heq ⊢
  linarith only [mul_le_mul_of_nonneg_left htime hv, hw, heq, hε]

end TetrominoDeposition.Sh.Upright.A2
