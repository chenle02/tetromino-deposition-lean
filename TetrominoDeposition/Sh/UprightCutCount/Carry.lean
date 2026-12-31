/- Le Chen. I12b sharp. Upright scores under translations. Adapted from Exchange.CutsCarry. -/
module

public import TetrominoDeposition.Sh.UprightCutCountTarget
public import TetrominoDeposition.Exchange.CutsMoments

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Shells.Interior (shiftPath shiftDecision)

variable {X Y : AxisZ} {s v β : ℝ} {d : ℤ} {a b : Layer} {p : History}
  {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {u : ℝ}

def BNear (X : AxisZ) (a b : Layer) (f : Price) (β : ℝ) (p : History) : Prop :=
  p.Across X none a b ∧ ∃ r M, scored f p r ∧
    IsGreatest {z | ∃ q : History, q.Across X none a b ∧ scored f q z} M ∧ M - r ≤ β

lemma carry_pay : pay (carry s d p) = pay p := by
  have h : Bar.actionReward ∘ moveStep s ∘ shiftDecision d = Bar.actionReward := by
    funext e
    rcases e with ⟨_,_|z,_⟩ <;> rfl
  simp only [pay,Bar.historyReward,carry,movePath,shiftPath,List.map_map]
  rw [show Bar.actionReward ∘ (moveStep s ∘ shiftDecision d) = Bar.actionReward from h]

lemma cost_shift : cost v (carry s d p) = cost v p := by
  have h : (carry s d p).duration = p.duration := by
    change time (moveLayer s p.last) - time (moveLayer s p.first) = _
    rw [time_move,time_move,History.duration]
    ring
  rw [cost,cost,carry_pay,h]

lemma score_carry (h : Rel s d X Y) (hp : p.Across X none a b)
    (hv : scored (Free site offer) p u) :
    (carry s d p).Across Y none (moveLayer s a) (moveLayer s b) ∧
      scored (Free (fun k => site k - d) offer) (carry s d p) u := by
  obtain ⟨r,⟨r1,r2,⟨k,hk,hr⟩,h2,h3⟩,rfl⟩ := hv
  refine ⟨carry_across h hp,r,⟨r1,r2,⟨k,?_,hr⟩,h2,h3⟩,by rw [carry_pay]⟩
  exact congrArg (· - d) hk

lemma near_carry (h : Rel s d X Y) (hp : BNear X a b (Free site offer) β p) :
    BNear Y (moveLayer s a) (moveLayer s b) (Free (fun k => site k - d) offer) β (carry s d p) := by
  obtain ⟨hp,r,M,hr,⟨⟨q,hq,hv⟩,hmax⟩,hb⟩ := hp
  refine ⟨carry_across h hp,r,M,(score_carry h hp hr).2,⟨⟨_,score_carry h hq hv⟩,?_⟩,hb⟩
  rintro _ ⟨q',hq',hv'⟩
  have h' := score_carry h.symm hq' hv'
  simp only [moveLayer_neg,sub_neg_eq_add,sub_add_cancel] at h'
  exact hmax ⟨_,h'⟩

lemma top_score (h : scored (Faces (Moments.top site offer) fun _ => ↑(0:ℝ)) p u) :
    scored (Free site offer) p u := by
  obtain ⟨r,⟨r1,r2,h2,h3,h4⟩,rfl⟩ := h
  exact ⟨r,⟨r1,r2,top_spec h2,h3,h4⟩,rfl⟩

lemma score_top (h : scored (Free site offer) p u) :
    ∃ u' ≥ u, scored (Faces (Moments.top site offer) fun _ => ↑(0:ℝ)) p u' := by
  obtain ⟨_,⟨_,r2,⟨k,hk,rfl⟩,h3,rfl⟩,rfl⟩ := h
  obtain ⟨x,hx,hle⟩ := top_ge (site := site) (offer := offer) k
  exact ⟨x+r2+pay p,by linarith,_,⟨x,r2,hk ▸ hx,h3,rfl⟩,rfl⟩

lemma near_top : BNear X a b (Faces (Moments.top site offer) fun _ => ↑(0:ℝ)) β p ↔
    BNear X a b (Free site offer) β p := by
  constructor
  · rintro ⟨hp,r,M,hr,⟨⟨q,hq,hv⟩,hmax⟩,hb⟩
    refine ⟨hp,r,M,top_score hr,⟨⟨q,hq,top_score hv⟩,?_⟩,hb⟩
    rintro y ⟨q',hq',hy⟩
    obtain ⟨z,hz,hz'⟩ := score_top hy
    exact hz.trans (hmax ⟨q',hq',hz'⟩)
  · rintro ⟨hp,r,M,hr,⟨⟨q,hq,hv⟩,hmax⟩,hb⟩
    obtain ⟨z,hz,hz'⟩ := score_top hr
    obtain ⟨w,hw,hw'⟩ := score_top hv
    have he := le_antisymm hw (hmax ⟨q,hq,top_score hw'⟩)
    refine ⟨hp,z,M,hz',⟨⟨q,hq,he.symm ▸ hw'⟩,?_⟩,by linarith⟩
    rintro y ⟨q',hq',hy⟩
    exact hmax ⟨q',hq',top_score hy⟩

end TetrominoDeposition.Sh.Upright.Cuts.B2
