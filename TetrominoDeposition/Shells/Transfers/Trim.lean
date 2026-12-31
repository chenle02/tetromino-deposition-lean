/-
Le Chen. Move the two faces to the first and last used launch. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertLoose
public import TetrominoDeposition.Shells.ReaderTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

/-- The two endpoint decisions may be the same launch. -/
def Tight (p : History) : Prop :=
  ∃ l u : ℝ, l ∈ certTimes p ∧ u ∈ certTimes p ∧ p.first = before l ∧ p.last = after u

variable {v a b r x y t : ℝ} {X : AxisZ} {p : History}

lemma decision_bounds (hp : p.Valid X none) (ht : t ∈ certTimes p) :
    p.first ≤ before t ∧ after t ≤ p.last := by
  obtain ⟨d,hd,rfl⟩ := ht
  obtain ⟨_,hb,c,hc,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨_,_,_,rfl,he,_⟩ := Diameter.splice_required.mp hr
  rw [he] at hb ⊢
  exact ⟨hc,hb⟩

private lemma score_uses (hv : 0 ≤ v) (hx : 0 < x) (hp : Success v a b r x y X p) :
    (certTimes p).Nonempty := by
  by_contra h
  have hn : p.steps = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
    h ⟨_,certTimes_mem hd⟩
  have ht : 0 ≤ p.duration := sub_nonneg.mpr (Prod.Lex.monotone_fst _ _ hp.1.2.2.1)
  have hs := hp.2.2.2.2
  simp only [History.centered,History.reward,hn,List.map_nil,List.sum_nil,Int.cast_zero] at hs
  exact hx.not_ge (hs.trans (sub_le_self _ (mul_nonneg hv ht)))

lemma trim_success (hv : 0 ≤ v) (hx : 0 < x) (hp : Success v a b r x y X p) :
    ∃ q, Success v a b r x y X q ∧ Tight q ∧ q.steps = p.steps := by
  have hf := certTimes_finite p
  have he : hf.toFinset.Nonempty := by
    obtain ⟨t,ht⟩ := score_uses hv hx hp
    exact ⟨t,hf.mem_toFinset.mpr ht⟩
  let l := hf.toFinset.min' he
  let u := hf.toFinset.max' he
  have hl : l ∈ certTimes p := hf.mem_toFinset.mp (Finset.min'_mem _ he)
  have hu : u ∈ certTimes p := hf.mem_toFinset.mp (Finset.max'_mem _ he)
  have hbound (s) (hs : s ∈ certTimes p) : l ≤ s ∧ s ≤ u :=
    ⟨Finset.min'_le _ _ (hf.mem_toFinset.mpr hs),Finset.le_max' _ _ (hf.mem_toFinset.mpr hs)⟩
  have ha := (decision_bounds hp.1 hl).1
  have hb := (decision_bounds hp.1 hu).2
  let q := {p with first := before l, last := after u}
  refine ⟨q,⟨?_,hp.2.1.trans ha,hb.trans hp.2.2.1,?_,?_⟩,⟨l,u,hl,hu,rfl,rfl⟩,rfl⟩
  · refine ⟨.inl rfl,.inr (.inl rfl),?_,hp.1.2.2.2.1,?_,?_⟩
    · exact (Selected.before_mono (hbound u hu).1).trans (Diameter.splice_before_lt_after u).le
    · intro d hd
      obtain ⟨had,_,c,_,hr⟩ := hp.1.2.2.2.2.1 d hd
      obtain ⟨t,e,ht,rfl,he,hz⟩ := Diameter.splice_required.mp hr
      have hs := hbound t ⟨d,hd,congrArg time he⟩
      exact ⟨had,he.trans_le (Selected.after_mono hs.2),_,Selected.before_mono hs.1,
        Diameter.splice_required.mpr ⟨t,e,ht,rfl,he,hz⟩⟩
    · intro c d z hc hd hr
      exact hp.1.2.2.2.2.2 c d z (ha.trans hc) (hd.trans hb) hr
  · intro c hc
    exact hp.2.2.2.1 c ⟨hc.1,ha.trans hc.2.1,hc.2.2.trans hb⟩
  · have hd : q.duration ≤ p.duration :=
      sub_le_sub (Prod.Lex.monotone_fst _ _ hb) (Prod.Lex.monotone_fst _ _ ha)
    exact hp.2.2.2.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hd hv) _)

end TetrominoDeposition.Shells.Transfers
