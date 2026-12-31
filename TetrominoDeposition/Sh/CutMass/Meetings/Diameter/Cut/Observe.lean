/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: SeeScore, SeeLeads, SeeBridge. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab Visible readSet readHistory readSet_meas readHistory_valid readHistory_iff read_start read_finish read_site LayerRead misses misses_iff probe_read)

universe u

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

/-- Observable quantities of one candidate, before testing validity. -/
structure Tracked (Y : Ω → AxisZ) (p : Ω → History) : Prop where
  start : Measurable (fun x => (p x).start)
  finish : Measurable (fun x => (p x).finish)
  reward : Measurable (fun x => pay (p x))
  site : ∀ c, LayerRead c → Measurable (fun x => (p x).site (c (Y x)))

lemma step_path (hY : Measurable Y) {c d : Layer} {E : Ω → History → Prop}
    (h : ∀ p, Tracked Y p → Visible Y (fun x => E x (p x))) :
    Visible Y (fun x => ∃ p : History, p.Across (Y x) none c d ∧ E x p) := by
  have H : Visible Y (fun x => ∃ i, Y x ∈ readSet c d i ∧ E x (readHistory c d i (Y x))) := by
    refine Visible.ex fun i => Visible.and (Visible.of_meas ((readSet_meas c d i).preimage hY))
      (h _ ⟨(read_start c d i).comp hY,(read_finish c d i).comp hY,
        by simp only [pay,readHistory,List.length_map]; exact measurable_const,
        fun u hu => (read_site c d i hu).comp hY⟩)
  refine H.congr fun x hx => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hx hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨i,hi,he⟩

lemma step_score (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p s, Tracked Y p → Measurable s → Visible Y (fun x => E x (p x) (s x))) :
    Visible Y (fun x => ∃ p s, Scores (slab a T (Y x)) (l.price (r x)) p s ∧ E x p s) := by
  have H : Visible Y (fun x => ∃ p : History,
      p.Across (Y x) none (before a) (after (a+T)) ∧
        ∃ i, l.admits i p.start p.finish ∧ E x p (r x i + pay p)) := by
    refine step_path hY fun p hp => Visible.ex fun i =>
      (Diameter.Visible.admits i hp.start hp.finish).and (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.reward
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,scores_iff.mpr ⟨hp,i,hi,rfl⟩,he⟩
  · rintro ⟨p,s,hp,he⟩
    obtain ⟨h',i,hi,rfl⟩ := scores_iff.mp hp
    exact ⟨p,h',i,hi,he⟩

end

section

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

lemma step_misses {p : AxisZ → History} (hp : Tracked id p) :
    Visible id (fun X => misses U X (p X)) := by
  refine Visible.all fun j => Visible.imp (Visible.of_meas ?_) (Visible.neg (Visible.of_meas ?_))
  · exact (probe_read _ _ j).inside _ _
  · exact (Set.to_countable U.sites).measurableSet.preimage (hp.site _ (probe_read _ _ j))

lemma step_clears (hs : Measurable s) :
    Visible id (fun X => Clears a T (l.price r) U floor X (s X)) := by
  refine (Diameter.Visible.level hs).and ?_
  have H : Visible id (fun X => ∃ p z, Scores (slab a T X) (l.price r) p z ∧
      misses U X p ∧ s X < z) :=
    step_score measurable_id measurable_const fun p z hp hz =>
      (step_misses hp).and (Visible.of_meas (measurableSet_lt hs hz))
  refine H.neg.congr fun X hX => ⟨?_,?_⟩
  · intro h p z hp hu
    exact le_of_not_gt fun hz => h ⟨p,z,hp,(misses_iff hX hp.1.1).mpr hu,hz⟩
  · rintro h ⟨p,z,hp,hu,hz⟩
    exact hz.not_ge (h p z hp ((misses_iff hX hp.1.1).mp hu))

lemma sees_leads : ∃ A, Reads (Leads a T (l.price r) U floor b) A := by
  have h : Visible id (Leads a T (l.price r) U floor b) :=
    step_score measurable_id measurable_const fun _ _ _ hs =>
      step_clears (hs.sub measurable_const)
  exact h

end

section

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

lemma sees_bridge : ∃ A, Reads (Bridge a T (l.price r) U floor b u t I z) A := by
  have H : Visible id (fun X =>
      ∃ p : History, p.Across X none (before a) (before u) ∧
      ∃ q : History, q.Across X none (before (u+t)) (after (a+T)) ∧
        p.finish ∈ I ∧ q.start ∈ I ∧ ∃ i, l.admits i p.start q.finish ∧
        Clears a T (l.price r) U floor X (r i + pay p + z + pay q - b)) := by
    refine step_path measurable_id fun p hp => step_path measurable_id fun q hq =>
      Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hp.finish))
      (Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hq.start)) ?_)
    refine Visible.ex fun i => (Diameter.Visible.admits i hp.start hq.finish).and (step_clears ?_)
    exact (((measurable_const.add hp.reward).add measurable_const).add hq.reward).sub
      measurable_const
  suffices Visible id (Bridge a T (l.price r) U floor b u t I z) from this
  refine H.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,q,hq,hi,hj,i,he,h⟩
    exact ⟨p,q,hp,hq,hi,hj,r i,Layout.price_iff.mpr ⟨i,he,rfl⟩,h⟩
  · rintro ⟨p,q,hp,hq,hi,hj,y,he,h⟩
    obtain ⟨i,hi',rfl⟩ := Layout.price_iff.mp he
    exact ⟨p,hp,q,hq,hi,hj,i,hi',h⟩

end

end TetrominoDeposition.Sh.Ramp.Cut
