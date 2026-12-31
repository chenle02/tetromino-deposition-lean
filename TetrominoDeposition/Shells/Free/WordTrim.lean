/-
Le Chen. Trim nonempty words to their extremal launches and realize empty words on the
first face. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.WordRestrict
public import TetrominoDeposition.Shells.Transfers.Trim

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

open Interior (certTimes_mem certTimes_finite)
open Transfers (Tight decision_bounds)

variable {S : Scales} {v a s : ℝ} {z i j : ℤ} {X : AxisZ} {p : History}

/-- Use a single canonical face for empty words, allowing distinct layers
at the same time for nonempty words. -/
def WordEnds (a : ℝ) (p : History) : Prop :=
  (p.first = before a ∧ p.last = before a) ∨ Tight p

private lemma word_empty (hv : 0 ≤ v) (hp : Between S a s z i j X p)
    (he : p.steps = []) :
    ∃ q, Between S a s z i j X q ∧ WordEnds a q ∧ p.centered v ≤ q.centered v := by
  let q : History := ⟨before a,before a,p.start,[]⟩
  have hq : q.Valid X none := by
    refine ⟨.inl rfl,.inl rfl,le_rfl,List.Pairwise.nil,?_,?_⟩
    · intro d hd
      cases hd
    · intro c d z hc hd hr
      obtain ⟨t,_,_,rfl,rfl,_⟩ := Diameter.splice_required.mp hr
      exact ((Diameter.splice_before_lt_after t).not_ge (hd.trans hc)).elim
  have hf : q.finish = p.finish := by
    simp [q,History.finish,History.site,History.word,he,Cell.tracedSites]
  have hd : 0 ≤ p.duration := sub_nonneg.mpr (Prod.Lex.monotone_fst _ _ hp.1.2.2.1)
  refine ⟨q,⟨hq,le_rfl,hp.2.1.trans (hp.1.2.2.1.trans hp.2.2.1),
    hp.2.2.2.1,hf.symm ▸ hp.2.2.2.2⟩,.inl ⟨rfl,rfl⟩,?_⟩
  have hr : p.reward = q.reward := by rw [History.reward,he]; rfl
  have hq' : q.duration = 0 := sub_self _
  rw [History.centered,History.centered,hr,hq',mul_zero,sub_zero]
  exact sub_le_self _ (mul_nonneg hv hd)

lemma word_trim (hc : Cutting X) (hv : 0 ≤ v) (hp : Between S a s z i j X p) :
    ∃ q, Between S a s z i j X q ∧ WordEnds a q ∧ p.centered v ≤ q.centered v := by
  by_cases he : p.steps = []
  · exact word_empty hv hp he
  have hf := certTimes_finite p
  have hh : hf.toFinset.Nonempty := by
    obtain ⟨e,hd⟩ := List.exists_mem_of_ne_nil _ he
    exact ⟨_,hf.mem_toFinset.mpr (certTimes_mem hd)⟩
  let l := hf.toFinset.min' hh
  let u := hf.toFinset.max' hh
  have hl : l ∈ certTimes p := hf.mem_toFinset.mp (Finset.min'_mem _ hh)
  have hu : u ∈ certTimes p := hf.mem_toFinset.mp (Finset.max'_mem _ hh)
  have hbound (t) (h : t ∈ certTimes p) : l ≤ t ∧ t ≤ u :=
    ⟨Finset.min'_le _ _ (hf.mem_toFinset.mpr h),Finset.le_max' _ _ (hf.mem_toFinset.mpr h)⟩
  have h₁ := (decision_bounds hp.1 hl).1
  have h₂ := (decision_bounds hp.1 hu).2
  have hw : p.Within (before l) (after u) :=
    ⟨h₁,(Selected.before_mono (hbound u hu).1).trans (Diameter.splice_before_lt_after u).le,h₂⟩
  have hd (e) (he : e ∈ p.steps) : before l < e.post ∧ e.post ≤ after u := by
    obtain ⟨_,_,_,_,hr⟩ := hp.1.2.2.2.2.1 e he
    obtain ⟨t,_,_,_,ht,_⟩ := Diameter.splice_required.mp hr
    have hb := hbound t ⟨e,he,congrArg time ht⟩
    rw [ht]
    exact ⟨(Selected.before_mono hb.1).trans_lt (Diameter.splice_before_lt_after t),
      Selected.after_mono hb.2⟩
  obtain ⟨q,hq,he',hs,hf',hr,hd'⟩ := word_restrict hc hp.1 (.inl rfl) (.inr (.inl rfl)) hw hd
  have ht : certTimes q = certTimes p := by rw [certTimes,certTimes,he']
  refine ⟨q,⟨hq.1,(hp.2.1.trans h₁).trans_eq hq.2.1.symm,
    hq.2.2.trans_le (h₂.trans hp.2.2.1),hs.symm ▸ hp.2.2.2.1,hf'.symm ▸ hp.2.2.2.2⟩,
    .inr ⟨l,u,ht.symm ▸ hl,ht.symm ▸ hu,hq.2⟩,?_⟩
  rw [History.centered,History.centered,hr]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hd' hv) _

end TetrominoDeposition.Shells.Free
