/- Le Chen. Square A4, identify the shifted post-face reader on every good field. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.QuietFace
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical Shells Anchor Exchange Cuts Cuts.Parts Cuts.Parts.Supply
open Cuts.Parts.Supply.Packed
open Shells.Variables (Scales)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

variable {d : Data} {z : Point} {r v K D : ℝ} {S : Scales}

open Refill (age listOf confined)

def translate (r : ℝ) (z : Cut) : Point := (z.1-3*r,z.2)

lemma translated (hz : Active d r z) : Inside d (6*r) (translate r z) := by
  obtain ⟨hx,hy⟩ := hz
  unfold Inside translate
  constructor <;> dsimp <;> linarith

def access (n : Counts) (v R H : ℝ) (y : ℤ) (a b : Layer) (i k : ℤ) : Prop :=
  ∃ q, path n a b q ∧ q.start = i ∧ q.finish = k ∧
    Refill.cost v q ≤ H ∧ q.Confined none {j | |(j : ℝ) - y| ≤ R}

lemma access_iff {R H : ℝ} {y i k : ℤ} {l h : Layer} :
    access n v R H y l h i k ↔ Connect n v R H y l h i k := by
  unfold access Connect
  apply exists_congr
  intro p
  refine and_congr_right fun hp => ?_
  rw [Refill.cost,History.duration,hp.2.1,hp.2.2]
  rfl

def sees (S : Scales) (d : Data) (n : Counts) (v K r : ℝ) (z : Point)
    (l h : Layer) (A : Sources) (p : History) : Prop :=
  d.nearWinner n A (K*S.B r) p ∧
  confined d p z.1 (8*r) z.2 (K*S.W r) ∧
  -(K*S.B r) ≤ Refill.cost v (p.restrict l h) ∧
  ∀ c (x : ℤ), IsLayer none c → age d c ∈ Icc z.1 (z.1+r) → |(x:ℝ)-z.2| ≤ 4*S.W r →
    access n v (K*S.W r) (K*S.B r) z.2 l c (p.site l) x ∧
    access n v (K*S.W r) (K*S.B r) z.2 c h x (p.site h)

lemma sees_iff {A : Sources} {p : History} (hr : 0 < r) (hz : Inside d r z) :
    sees S d n v K r z (lo d z r) (rightFace d z r) A p ↔
    PostCentre S d n v K r z.1 z.2 A p := by
  have htime : time (rightFace d z r) - time (lo d z r) = 4*r := (room hr hz).2.2.2
  have hc : Refill.cost v (p.restrict (lo d z r) (rightFace d z r)) =
      v * (4*r) - pay (p.restrict (lo d z r) (rightFace d z r)) := by
    unfold Refill.cost
    change v * (time (rightFace d z r) - time (lo d z r)) - _ = _
    rw [htime]
  have hl := hz.1
  have hu := hz.2
  constructor
  · rintro ⟨hp,hw,hh,ha⟩
    refine ⟨hp,?_,?_,?_⟩
    · rintro t ⟨ht,ht'⟩ e
      refine hw _ ⟨(layer_on d t e).1,?_⟩
      rw [age,layer_time ⟨by linarith,by linarith⟩,abs_le]
      constructor <;> linarith
    · rw [hc] at hh
      unfold rightFace lo at hh
      linarith only [hh]
    · rintro t ⟨ht,ht'⟩ e i hi'
      obtain ⟨h₁,h₂⟩ := ha _ i (layer_on d t e).1 (by
        rw [age,layer_time ⟨by linarith,by linarith⟩,sub_add_cancel]
        exact ⟨ht,ht'⟩) hi'
      exact ⟨access_iff.mp h₁,access_iff.mp h₂⟩
  rintro ⟨hp,hw,hh,ha⟩
  refine ⟨hp,?_,?_,?_⟩
  · rintro c ⟨hc',hb⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    unfold age at h₁ h₂
    obtain ⟨e,he⟩ := faces (d := d) hc' ⟨by linarith,by linarith⟩
    have h := hw (time c + d.T) ⟨by linarith,by linarith⟩ e
    rw [he] at h
    exact h
  · rw [hc]
    unfold rightFace lo
    linarith only [hh]
  rintro c i hc' ⟨h₁,h₂⟩ hi'
  unfold age at h₁ h₂
  obtain ⟨e,he⟩ := faces (d := d) hc' ⟨by linarith,by linarith⟩
  have h := ha _ ⟨h₁,h₂⟩ e i hi'
  rw [he] at h
  exact ⟨access_iff.mpr h.1,access_iff.mpr h.2⟩

lemma encounter_iff (hr : 0 < r) (hz : Active d r z) :
    (box d S D r z).Encounter S n v K ↔ PostCandidate S d n v K (6*r) (translate r z) := by
  let w := translate r z
  have hi' : Inside d (6*r) w := translated hz
  have h₁ := hi'.1
  have h₂ := hi'.2
  have hl : (box d S D r z).left = lo d w (6*r) := by
    have h := layer_time (d := d) (t := w.1-2*(6*r)) ⟨by linarith,by linarith⟩ false
    have he : -((d.T - (w.1-2*(6*r)).toNNReal : Time) : ℝ) = z.1-15*r-d.T :=
      h.trans (by dsimp [w,translate]; ring)
    exact congrArg Shells.before he.symm
  have hu : (box d S D r z).right = rightFace d w (6*r) := by
    have h := layer_time (d := d) (t := w.1+2*(6*r)) ⟨by linarith,by linarith⟩ true
    have he : -((d.T - (w.1+2*(6*r)).toNNReal : Time) : ℝ) = z.1+9*r-d.T :=
      h.trans (by dsimp [w,translate]; ring)
    exact congrArg Shells.after he.symm
  change (∃ p : Bool → History, ((p true).restrict (pre d.T) (box d S D r z).left).Apart
      ((p false).restrict (pre d.T) (box d S D r z).left) none ∧
    ∀ j, sees S d n v K (6*r) w (box d S D r z).left (box d S D r z).right (listOf d j) (p j)) ↔ _
  rw [hl,hu]
  have hr' : 0 < 6*r := by positivity
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨hi',p true,p false,(sees_iff hr' hi').mp (h true),(sees_iff hr' hi').mp (h false),hp⟩
  rintro ⟨_,p,q,hp,hq,ha⟩
  refine ⟨(fun j => if j then p else q),ha,fun j => (sees_iff hr' hi').mpr ?_⟩
  cases j
  · exact hq
  · exact hp

end TetrominoDeposition.Sh.AnchorTestCount
