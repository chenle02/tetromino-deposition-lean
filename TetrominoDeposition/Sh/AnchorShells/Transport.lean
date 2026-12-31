/-
Le Chen. Square IV.2. Move the short bounds and free-end price test back to the square clocks.
Book, Chapter 20. The path comparison fixes the offered site of the given path.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Links
public import TetrominoDeposition.Sh.Anchor.Closure
public import TetrominoDeposition.Sh.CommonShellsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (nearTime nearSite time_mono ordinary)
open Cell (AxisZ)

variable {d : Data} {z : Cut} {X : AxisZ} {n : Counts} {a b c : Layer}
  {p : History} {v r K Z δ η B W H R L : ℝ}

/-- Absolute signed time of a cut of the given age. -/
def origin (d : Data) (z : Cut) : ℝ := z.1 - d.T

lemma pre_time (T : Time) : time (pre T) = -(T:ℝ) := rfl
lemma last_time : time (post 0) = 0 := by simp [post,after,time]

lemma window_near (h : CommonShell.Window d z R a) :
    nearTime R (moveLayer (-origin d z) a) := by
  rw [nearTime,move_time,origin,show time a + -(z.1 - d.T) = age d a - z.1 by
    unfold age; ring]
  exact h.1.2

lemma window_end (h : CommonShell.Window d z R a) : time a ≤ 0 :=
  (time_mono h.2.2).trans_eq last_time

lemma sub_site {x y : ℤ} (hx : |(x:ℝ)-y| ≤ R) : nearSite R (x-y) := by
  rwa [nearSite,Int.cast_sub]

lemma elapsed_move (s : ℝ) (a b : Layer) :
    Variables.elapsed (moveLayer s a) (moveLayer s b) = time b - time a := by
  rw [Variables.elapsed,move_time,move_time]; ring

lemma transfer_short (h : View (origin d z) z.2 X n)
    (hl : Variables.Square.Links X v r W B 56 K L) :
    CommonShell.Short d n z v W B r K L := by
  intro a b x y ha hb hx hy
  let s := origin d z
  obtain ⟨up,low⟩ := hl (moveLayer (-s) a) (moveLayer (-s) b) (x-z.2) (y-z.2)
    (moveLayer_isLayer ha.1.1) (moveLayer_isLayer hb.1.1)
    (window_near ha) (window_near hb) (sub_site hx) (sub_site hy)
  constructor
  · intro ht
    rw [elapsed_move] at up
    obtain ⟨p,hp,hc,hbnd⟩ := up ht
    refine ⟨carry s z.2 p,h.inward (window_end hb) hp.1,?_,?_,?_,?_⟩
    · rw [carry_start,hp.2.1,sub_add_cancel]
    · rw [carry_finish,hp.2.2,sub_add_cancel]
    · rw [carry_price,← History.anchorCost_eq hp.1.1]
      exact hc
    · intro c hon
      have hr := hbnd _ (carry_off_layer hon)
      have he := carry_site (s := s) (y := z.2) p (moveLayer (-s) c)
      rw [moveLayer_neg'] at he
      change |((carry s z.2 p).site c:ℝ)-z.2| ≤ L*W
      rw [he,Int.cast_add,add_sub_cancel_right]
      exact hr
  · intro p hp hs he
    have hp' := h.outward (window_end hb) hp
    have hlow := low (carry (-s) (-z.2) p)
      ⟨hp',by rw [carry_start,hs,sub_eq_add_neg],by rw [carry_finish,he,sub_eq_add_neg]⟩
    rwa [History.anchorCost_eq hp'.1,carry_price] at hlow

lemma ordinary_eq {a : Layer} (ha : IsLayer none a) : ordinary a = a := by
  apply ite_eq_right
  rintro rfl
  rcases ha with h|h|⟨h,_⟩
  · exact Variables.before_between.ne h.symm
  · exact Variables.between_after.ne h
  · exact h rfl

lemma maximum_ge (hn : good n) {T : Time} {A : Sources} (i : Fin A.size)
    (hp : path n (pre T) (post 0) p) (hx : p.start = A.site i) :
    A.offer i + pay p ≤ Vacancy.maximum n T A :=
  le_csSup (totals_finite hn A _ _).bddAbove ⟨p,hp,i,hx,rfl⟩

/-- The offered score of an option path is compared to the ordinary
maximum. This gives a price comparison for every ordinary competitor
with the same start and a free terminal site. -/
lemma offered (hn : good n) {A : Sources} {T : Time} {s : ℝ} {y : ℤ} {o : ZeroOption}
    (h : View s y X n) (i : Fin A.size)
    (hp : p.Across X o (moveLayer (-s) (pre T)) (moveLayer (-s) (post 0)))
    (hx : p.start + y = A.site i)
    (hv : Vacancy.maximum n T A - B ≤ A.offer i + p.anchorReward) (v : ℝ) :
    Variables.Square.Offered X o v B p := by
  refine ⟨hp.1,?_⟩
  intro q hq he
  rw [hp.2.1,hp.2.2,
    ordinary_eq (moveLayer_isLayer (show IsLayer none (pre T) from .inl rfl)),
    ordinary_eq (moveLayer_isLayer (show IsLayer none (post 0) from .inr (.inl rfl)))] at hq
  have hmax := maximum_ge hn i (h.inward last_time.le hq)
    (by rw [carry_start,he,hx])
  rw [carry_pay] at hmax
  have hdur : p.duration = q.duration := by
    rw [History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  rw [History.anchorCost,History.anchorCost,hdur,History.anchorReward_eq hq.1]
  unfold pay at hmax
  linarith only [hv,hmax]

lemma apply_long {o : ZeroOption}
    (h : CommonShell.Ready d z r H)
    (run : Variables.Square.LongPaths X o v r W B 56 K L δ η (d.n^H))
    (hp : p.Across X o (moveLayer (-origin d z) (pre d.T)) (moveLayer (-origin d z) (post 0)))
    (ho : Variables.Square.Offered X o v B p) (hx : nearSite (d.n^H) p.start)
    (hv : Variables.Visit p o (56*r) (K*W)) :
    Variables.Square.Controlled p o v (56*r) (L*W) (L*B) (δ*r) (η*W) := by
  have he : p.duration = (d.T:ℝ) := by
    rw [History.duration,hp.2.1,hp.2.2,move_time,move_time,pre_time,last_time]; ring
  apply run p (h.2.1.trans_eq he.symm) (he.le.trans h.2.2.1) _ _ ho hx hv
  · rw [hp.2.1,move_time,pre_time,origin]
    linarith only [h.1.1]
  · rw [hp.2.2,move_time,last_time,origin]
    linarith only [h.1.2]

end TetrominoDeposition.Sh.AnchorShell
