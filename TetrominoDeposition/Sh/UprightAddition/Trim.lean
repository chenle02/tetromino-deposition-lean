/-
Le Chen. T:sh-order, I11c. Trim to the first and last used launches. Book, Chapter 20. Adapts
Shells.Common.PathTrim and Shells.Transfers.Trim.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Payment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior (certTimes certTimes_finite certTimes_mem)
open Transfers (Tight decision_bounds)
variable {A : Payment} {u b y w v : ℝ} {p : History} {X : AxisZ}

/-- A large displacement can violate the penalty even at a negative score.
Nonemptiness of the word suffices to trim both ends. -/
lemma trim (A : Payment) (hp : Segment u b y w X p) (hv : 0 ≤ v) (hn : p.steps ≠ []) :
    ∃ q, Segment u b y w X q ∧ Tight q ∧ q.steps = p.steps ∧ q.displacement = p.displacement ∧
      score A v p ≤ score A v q := by
  have hf := certTimes_finite p
  have hh : hf.toFinset.Nonempty := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨_,hf.mem_toFinset.mpr (certTimes_mem hd)⟩
  let l := hf.toFinset.min' hh
  let r := hf.toFinset.max' hh
  have hl : l ∈ certTimes p := hf.mem_toFinset.mp (Finset.min'_mem _ hh)
  have hr : r ∈ certTimes p := hf.mem_toFinset.mp (Finset.max'_mem _ hh)
  have hbound (t) (h : t ∈ certTimes p) : l ≤ t ∧ t ≤ r :=
    ⟨Finset.min'_le _ _ (hf.mem_toFinset.mpr h),Finset.le_max' _ _ (hf.mem_toFinset.mpr h)⟩
  have ha := (decision_bounds hp.1 hl).1
  have hb := (decision_bounds hp.1 hr).2
  let q := {p with first := before l, last := after r}
  have hq : q.Valid X none := by
    refine ⟨.inl rfl,.inr (.inl rfl),?_,hp.1.2.2.2.1,?_,?_⟩
    · exact (Selected.before_mono (hbound r hr).1).trans (Diameter.splice_before_lt_after r).le
    · intro d hd
      obtain ⟨had,_,c,_,hs⟩ := hp.1.2.2.2.2.1 d hd
      obtain ⟨t,e,ht,rfl,he,hz⟩ := Diameter.splice_required.mp hs
      have hm := hbound t ⟨d,hd,congrArg time he⟩
      exact ⟨had,he.trans_le (Selected.after_mono hm.2),_,Selected.before_mono hm.1,
        Diameter.splice_required.mpr ⟨t,e,ht,rfl,he,hz⟩⟩
    · intro c d z hc hd hs
      exact hp.1.2.2.2.2.2 c d z (ha.trans hc) (hd.trans hb) hs
  refine ⟨q,⟨hq,hp.2.1.trans ha,hb.trans hp.2.2.1,?_⟩,⟨l,r,hl,hr,rfl,rfl⟩,rfl,?_,?_⟩
  · intro c hc
    exact hp.2.2.2 c ⟨hc.1,ha.trans hc.2.1,hc.2.2.trans hb⟩
  · have he : p.finish = q.finish := Free.word_finish hq hb
    exact congrArg (fun z => z - p.start) he.symm
  · have hd : q.duration ≤ p.duration :=
      sub_le_sub (Prod.Lex.monotone_fst _ _ hb) (Prod.Lex.monotone_fst _ _ ha)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hd hv) _

lemma trim_success {a b x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) (hp : High A v a b w x y X p) :
    ∃ q, High A v a b w x y X q ∧ Tight q ∧ q.steps = p.steps := by
  have hsum : a+(b-a) = b := by ring
  have hs : Segment a (b-a) y w X p :=
    ⟨hp.1,hp.2.1,by rw [hsum]; exact hp.2.2.1,hp.2.2.2.1⟩
  obtain ⟨q,hq,ht,he,_,hc⟩ := trim A hs hv (steps_ne_nil hv hx hp)
  refine ⟨q,⟨hq.1,hq.2.1,?_,hq.2.2.2,hp.2.2.2.2.trans hc⟩,ht,he⟩
  rw [← hsum]
  exact hq.2.2.1

end TetrominoDeposition.Sh.A3
