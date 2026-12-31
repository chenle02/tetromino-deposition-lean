/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Preserve bar rewards and recover every translated
path including zero duration. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFilms
public import TetrominoDeposition.Sh.UprightRefillProofScores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.Moments (carry carry_site carry_restrict carry_on carry_of_on time_move)
open Shells.Interior (shiftPath shiftDecision shiftAxis shift_launch shift_across shift_undo)
variable {X : AxisZ} {m : Counts} {s v : ℝ} {z : ℤ} {a b : Layer} {p q : History}

lemma duration : (carry s z p).duration = p.duration := by
  change time (moveLayer s p.last) - time (moveLayer s p.first) = _
  rw [time_move,time_move,History.duration]
  ring

lemma reward : pay (carry s z p) = pay p := by
  have ha : Bar.actionReward ∘ moveStep s ∘ shiftDecision z = Bar.actionReward := by
    funext u
    rcases u with ⟨_,_|_,_⟩ <;> rfl
  simp only [pay,Bar.historyReward,carry,movePath,shiftPath,List.map_map,ha]

lemma price : cost v (carry s z p) = cost v p := by
  rw [cost,cost,duration,reward]

lemma subprice : cost v ((carry s z p).restrict (moveLayer s a) (moveLayer s b)) =
    cost v (p.restrict a b) := by rw [carry_restrict,price]

lemma Sees.sameLaunches (h : Sees s z m X) (a : Layer) (hb : time b ≤ 0) :
    SameLaunches s a b (shiftAxis z (Anchor.axis m)) X := by
  intro t i e _ ht
  exact (h t ((show t ≤ time b from Prod.Lex.monotone_fst _ _ ht).trans hb) i e).trans
    (shift_launch z i t e).symm

lemma Sees.across (h : Sees s z m X) (hb : time b ≤ 0) (hp : path m a b p) :
    (carry s z p).Across X none (moveLayer s a) (moveLayer s b) :=
  movePath_across ((shift_across z).mpr hp) (h.sameLaunches _ hb)

lemma Sees.recover (h : Sees s z m X) (hb : time b ≤ 0)
    (hq : q.Across X none (moveLayer s a) (moveLayer s b)) :
    ∃ p, path m a b p ∧ q = carry s z p := by
  obtain ⟨f,hf,he⟩ := of_moved (h.sameLaunches _ hb) hq
  have hback : shiftPath z (shiftPath (-z) f) = f := by simpa using shift_undo f (-z)
  refine ⟨shiftPath (-z) f,(shift_across z).mp ?_,?_⟩
  · rwa [hback]
  · rw [carry,hback,he]

def offers (A : Ordered.Offers) (z : ℤ) : Ordered.Offers :=
  ⟨A.size,A.nonempty,fun i => A.site i-z,A.offer,A.j-z⟩

lemma scores {A : Ordered.Offers} {r : ℝ} :
    scored (Free (fun i => A.site i-z) A.offer) (carry s z p) r ↔
      ∃ i, p.start = A.site i ∧ r = A.offer i + pay p := by
  change scored (Free (offers A z).site (offers A z).offer) _ _ ↔ _
  rw [Box.ticket_iff,reward]
  change (∃ i, p.start-z = A.site i-z ∧ r = A.offer i + pay p) ↔ _
  simp only [sub_left_inj]

lemma Sees.values (h : Sees s z m X) (H : Time) (A : Ordered.Offers) :
    {a | ∃ q : History, q.Across X none (moveLayer s (pre H)) (moveLayer s (pre 0)) ∧
      scored (Free (fun i => A.site i-z) A.offer) q a} = Box.values m H A := by
  have hb : time (pre 0) ≤ 0 := by simp [time,pre,Shells.before]
  ext a
  constructor
  · rintro ⟨q,hq,ha⟩
    obtain ⟨p,hp,rfl⟩ := h.recover hb hq
    exact ⟨p,hp,scores.mp ha⟩
  · rintro ⟨p,hp,ha⟩
    exact ⟨_,h.across hb hp,scores.mpr ha⟩

lemma ordinary_pre (s : ℝ) (H : Time) :
    Variables.ordinary (moveLayer s (pre H)) = moveLayer s (pre H) := by
  refine ite_eq_right fun h => ?_
  have : (0:Fin 3) = 1 := congrArg (fun c : Layer => (ofLex c).2) h
  exact absurd this (by decide)

lemma Sees.competes {A : Ordered.Offers} {d : Data} {b' l : ℝ} (h : Sees s z m X)
    (hm : good m) (hp : Box.nearList d m A l p) (hl : l ≤ b') :
    Swaps.Competes X none (Free (fun i => A.site i-z) A.offer) b' (carry s z p) := by
  obtain ⟨hp,r,hi,-,hgap⟩ := hp
  have hc := h.across (by simp [time,pre,Shells.before]) hp
  refine ⟨hc.1,Box.maximum m d.H A,r,?_,scores.mpr hi,by linarith⟩
  rw [hc.2.1,hc.2.2,ordinary_pre,ordinary_pre,h.values]
  exact Box.totals_max hm A _

end TetrominoDeposition.Sh.Upright.Refill.Films
