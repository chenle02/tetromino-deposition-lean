/-
Le Chen. A2, Chapter 20. Trim and extend without changing old decisions. Adapted from
Shells/Free/{Objects,WordTrim,WordExact,WordApprox} for the square reward.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.PartsTarget
public import TetrominoDeposition.Shells.Free.Combine

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Free (Between bin anchor cuts cuts_countable)

open Anchor (pay)
open Interior (certTimes certTimes_mem certTimes_finite)
open Transfers (decision_bounds)
open Shells.Free (WordEnds word_restrict word_pad word_finite word_cuts)

/-- Every old post remains a post when the sites on the old interval
are preserved and its launches are still present. This counts stays too. -/
lemma pay_mono {X Y : AxisZ} {p q : History} (hp : p.Valid X none) (hq : q.Valid Y none)
    (hl : q.first ≤ p.first) (hu : p.last ≤ q.last)
    (he : ∀ c, p.On none c → q.site c = p.site c)
    (h : ∀ t z, Launch X t z → Launch Y t z) : pay p ≤ pay q := by
  classical
  have nd (r : History) {U : AxisZ} (hr : r.Valid U none) :
      (r.steps.map Decision.post).Nodup :=
    (List.pairwise_map.mpr hr.2.2.2.1).imp fun hx => ne_of_lt hx
  have sub : (p.steps.map Decision.post).toFinset ⊆ (q.steps.map Decision.post).toFinset := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hb,b,hb'⟩ := Selected.action_before hp d hd
    rw [← he _ hb] at hb'
    obtain ⟨_,ha⟩ := decision_bounds hp (certTimes_mem hd)
    obtain ⟨e,he',heq,_⟩ := hq.2.2.2.2.2 _ _ _
      (hl.trans hb.2.1) (ha.trans hu)
      (Diameter.splice_required.mpr ⟨_,b,h _ _ hb',rfl,rfl,rfl⟩)
    obtain ⟨_,_,_,_,hd'⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨_,_,_,_,hdp,_⟩ := Diameter.splice_required.mp hd'
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨e,he',heq.trans (by rw [hdp]; rfl)⟩)
  have k := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (nd p hp),List.toFinset_card_of_nodup (nd q hq),
    List.length_map,List.length_map] at k
  exact Nat.cast_le.mpr k

def weight (S : Scales) (v rate s : ℝ) (p : History) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate * (gain v p / S.B s)))

def value (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (X : AxisZ) : ℝ≥0∞ :=
  ⨆ p : History, ⨆ (_ : Between S a s z i j X p), weight S v rate s p

lemma gain_eq (v : ℝ) (p : History) : gain v p = pay p - v * p.duration := rfl

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {X : AxisZ} {t : ℝ≥0∞} {p : History}

private lemma word_empty (hv : 0 ≤ v) (hp : Between S a s z i j X p)
    (he : p.steps = []) :
    ∃ q, Between S a s z i j X q ∧ WordEnds a q ∧ gain v p ≤ gain v q := by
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
  have hr : pay p = pay q := by rw [pay,he]; rfl
  have hq' : q.duration = 0 := sub_self _
  rw [gain_eq,gain_eq,hr,hq',mul_zero,sub_zero]
  exact sub_le_self _ (mul_nonneg hv hd)

lemma word_trim (hc : Cutting X) (hv : 0 ≤ v) (hp : Between S a s z i j X p) :
    ∃ q, Between S a s z i j X q ∧ WordEnds a q ∧ gain v p ≤ gain v q := by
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
  obtain ⟨q,hq,he',hs,hf',-,hd'⟩ := word_restrict hc hp.1 (.inl rfl) (.inr (.inl rfl)) hw hd
  have ht : certTimes q = certTimes p := by rw [certTimes,certTimes,he']
  refine ⟨q,⟨hq.1,(hp.2.1.trans h₁).trans_eq hq.2.1.symm,
    hq.2.2.trans_le (h₂.trans hp.2.2.1),hs.symm ▸ hp.2.2.2.1,hf'.symm ▸ hp.2.2.2.2⟩,
    .inr ⟨l,u,ht.symm ▸ hl,ht.symm ▸ hu,hq.2⟩,?_⟩
  rw [gain_eq,gain_eq,show pay q = pay p by rw [pay,pay,he']]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hd' hv) _

private lemma word_max (hx : RegularAxis X) (hc : Cutting X) (hf : FiniteSearch X)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) :
    ∃ w : ℝ, Moment S v rate a s z i j X w := by
  let f (p : History) := Real.exp (rate * (gain v p / S.B s))
  let D := {p | Between S a s z i j X p ∧ WordEnds a p}
  let E := insert (0:ℝ) (f '' D)
  have hD : D.Finite := word_finite hx hf hs
  have hE : E.Finite := (hD.image f).insert _
  have hn : E.Nonempty := ⟨0,.inl rfl⟩
  have hm := hn.isGreatest_csSup hE
  refine ⟨sSup E,?_,?_⟩
  · rcases hm.1 with he|⟨p,hp,he⟩
    · exact .inl he
    · exact .inr ⟨p,hp.1,he⟩
  · rintro w (he|⟨p,hp,rfl⟩)
    · exact hm.2 (.inl he)
    obtain ⟨q,hq,he,hc⟩ := word_trim hc hv hp
    have hh : f p ≤ f q := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hb.le) hr.le)
    exact hh.trans (hm.2 (.inr ⟨q,⟨hq,he⟩,rfl⟩))

lemma value_exact (hx : RegularAxis X) (hc : Cutting X) (hf : FiniteSearch X)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) :
    ∃ w : ℝ, 0 ≤ w ∧ value S v rate a s z i j X = ENNReal.ofReal w ∧
      Moment S v rate a s z i j X w := by
  obtain ⟨w,hw⟩ := word_max (a := a) (z := z) (i := i) (j := j) hx hc hf hv hr hs hb
  refine ⟨w,hw.2 (.inl rfl),le_antisymm ?_ ?_,hw⟩
  · exact iSup_le fun p => iSup_le fun hp =>
      ENNReal.ofReal_le_ofReal (hw.2 (.inr ⟨p,hp,rfl⟩))
  · rcases hw.1 with he|⟨p,hp,rfl⟩
    · rw [he,ENNReal.ofReal_zero]
      exact bot_le
    · unfold value
      exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma word_margin {p : History} (ht : t < weight S v rate s p) :
    ∃ ε : ℝ, 0 < ε ∧
      t < ENNReal.ofReal (Real.exp (rate * ((gain v p - v*(2*ε)) / S.B s))) := by
  let f := fun e : ℝ => ENNReal.ofReal (Real.exp (rate * ((gain v p - v*(2*e)) / S.B s)))
  have hf : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  have h₀ : t < f 0 := by simpa only [f,weight,mul_zero,sub_zero] using ht
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), t < f e :=
    (hf.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀))
  exact ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and hh).exists

lemma candidate_approx (hx : RegularAxis X) (_hc : Cutting X) (hv : 0 ≤ v)
    (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) (ht : t < value S v rate a s z i j X) :
    ∃ p, Free.Candidate S a s z i j X p ∧ t < weight S v rate s p := by
  obtain ⟨p,ht⟩ := lt_iSup_iff.mp ht
  obtain ⟨hp,ht⟩ := lt_iSup_iff.mp ht
  obtain ⟨ε,he,hε⟩ := word_margin ht
  obtain ⟨l,hl,u,hu,hlt,h₁,h₂,hd⟩ := word_cuts hs hp.2.1 hp.1.2.2.1 hp.2.2.1 he
  obtain ⟨q,hq,hstart,hend,_,heq⟩ := word_pad hx hp.1 h₁ h₂ hlt
  have hq' : Between S a s z i j X q :=
    ⟨hq.1,(Selected.before_mono hl.1.1).trans_eq hq.2.1.symm,
      hq.2.2.trans_le (Selected.after_mono hu.1.2),hstart.symm ▸ hp.2.2.2.1,
      hend.symm ▸ hp.2.2.2.2⟩
  refine ⟨q,⟨hq',l,hl,u,hu,hlt,hq.2⟩,hε.trans_le (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hb.le) hr.le)))⟩
  have htime : q.duration ≤ p.duration + 2*ε := by
    rw [History.duration,hq.2.1,hq.2.2]
    exact hd
  have hw := pay_mono hp.1 hq.1 (hq.2.1.trans_le h₁) (h₂.trans_eq hq.2.2.symm)
    (fun c _ => congrFun heq c) (fun _ _ h => h)
  rw [gain_eq,gain_eq]
  linarith only [mul_le_mul_of_nonneg_left htime hv,
    hw]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
