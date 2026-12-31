/-
Le Chen. T:sh-order, I10f. Quiet boundary faces for total cost. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightRepeatProofSampling
public import TetrominoDeposition.Sh.UprightLocalProofRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open CuttingPlanarity (cutting site_initial)
open Variables (cut_endpoints join_endpoints time_mono)

variable {X : AxisZ} {a b l u : Layer} {A B J : Set ℤ} {r v : ℝ}

/-- Each endpoint time is allowed to have two different layers. -/
def Passage (v r : ℝ) (a b : Layer) (A B J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, p.Across X none a b ∧ p.start ∈ A ∧ p.finish ∈ B ∧
    p.Confined none J ∧ cost v p ≤ r

private lemma off {c d : Layer} {i : ℤ} {z : Option Cell.Tag} (ht : time a = time b)
    (hq : ∀ z, ¬ Launch X (time a) z) (hl : a ≤ c) (hu : d ≤ b) :
    ¬ Required X none i c d z := by
  intro h
  obtain ⟨s,e,he,rfl,rfl,_⟩ := Diameter.splice_required.mp h
  have eq : time a = s := le_antisymm (time_mono hl) ((time_mono hu).trans_eq ht.symm)
  exact hq (i,e) (eq.symm ▸ he)

private lemma passive_site {i j : ℤ} {p : History} (h : Endpoints X none a b i j p)
    (ht : time a = time b) (hq : ∀ z, ¬ Launch X (time a) z) : i = j ∧ cost v p = 0 := by
  have he : p.steps = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨-,hu,c,hl,hc⟩ := h.1.1.2.2.2.2.1 d hd
    exact off ht hq (h.1.2.1.symm.trans_le hl) (hu.trans_eq h.1.2.2) hc
  constructor
  · rw [← h.2.1, ← h.2.2]
    simp [History.finish, History.site, History.word, he, Cell.tracedSites]
  · simp [cost,History.duration,h.1.2.1,h.1.2.2,ht,pay,Bar.historyReward,he]

private lemma passive_path {i : ℤ} (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (ht : time a = time b) (hq : ∀ z, ¬ Launch X (time a) z) (hi : i ∈ J) :
    ∃ p, Endpoints X none a b i i p ∧ p.Confined none J ∧ cost v p = 0 := by
  let p : History := ⟨a,b,i,[]⟩
  have hs : ∀ c, p.site c = i := by
    intro c
    simp [p, History.site, History.word, Cell.tracedSites]
  refine ⟨p, ⟨⟨⟨ha,hb,hab,by simp [p],by simp [p],?_⟩,rfl,rfl⟩,rfl,hs b⟩,
    fun c _ => (hs c).symm ▸ hi, ?_⟩
  · intro c d z h₁ h₂ h
    exact (off ht hq h₁ h₂ h).elim
  · simp [cost,History.duration,p,ht,pay,Bar.historyReward]

lemma extend_faces (hl : IsLayer none l) (hu : IsLayer none u)
    (ha : IsLayer none a) (hb : IsLayer none b)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u) (ht : time l = time a) (hs : time b = time u)
    (hq : ∀ z, ¬ Launch X (time l) z) (hq' : ∀ z, ¬ Launch X (time b) z) :
    Passage v r a b A B J X ↔ Passage v r l u A B J X := by
  have hc := cutting X
  constructor
  · rintro ⟨p,hp,hA,hB,hJ,hr⟩
    have i : p.start ∈ J := by
      rw [← site_initial hp.1]
      exact hJ _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
    have j : p.finish ∈ J := hJ _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
    obtain ⟨p₁,e₁,c₁,b₁⟩ := passive_path (v := v) hl ha hla ht hq i
    obtain ⟨p₂,e₂,c₂,b₂⟩ := passive_path (v := v) hb hu hbu hs hq' j
    have e : Endpoints X none a b p.start p.finish p := ⟨hp,rfl,rfl⟩
    have e₀ := join_endpoints hc e₁ e
    have ef := join_endpoints hc e₀ e₂
    have c₀ := Interior.cyl_join hc e₁.1 hp e₁.2.2 c₁ hJ
    exact ⟨_,ef.1,ef.2.1.symm ▸ hA,ef.2.2.symm ▸ hB,
      Interior.cyl_join hc e₀.1 e₂.1 (e₀.2.2.trans e₂.2.1.symm) c₀ c₂,
      by
        rw [Ordinary.joined Repetition.additive v (e₀.1.2.2.trans e₂.1.2.1.symm),
          Ordinary.joined Repetition.additive v (e₁.1.2.2.trans e.1.2.1.symm),b₁,b₂,zero_add,add_zero]
        exact hr⟩
  · rintro ⟨p,hp,hA,hB,hJ,hr⟩
    have on : ∀ c, IsLayer none c → l ≤ c → c ≤ u → p.On none c := fun _ h h₁ h₂ =>
      ⟨h,hp.2.1.trans_le h₁,h₂.trans_eq hp.2.2.symm⟩
    have ca := on a ha hla (hab.trans hbu)
    have cb := on b hb (hla.trans hab) hbu
    have clu := hla.trans (hab.trans hbu)
    obtain ⟨eq₁,h₁⟩ := passive_site (v := v) (cut_endpoints hc hp.1 (on l hl le_rfl clu) ca hla) ht hq
    obtain ⟨eq₂,h₂⟩ := passive_site (v := v) (cut_endpoints hc hp.1 cb (on u hu clu le_rfl) hbu) hs hq'
    rw [← hp.2.1,site_initial hp.1] at eq₁
    rw [← hp.2.2] at eq₂
    have e := cut_endpoints hc hp.1 ca cb hab
    refine ⟨_,e.1,by rw [e.2.1,← eq₁]; exact hA,by rw [e.2.2,eq₂]; exact hB,
      Interior.cyl_restrict hc hp.1 hJ ha hb ⟨ca.2.1,hab,cb.2.2⟩,?_⟩
    rw [Ordinary.three Repetition.additive hc hp.1 ca cb hab v,hp.2.1,hp.2.2,
      h₁,h₂,zero_add,add_zero] at hr
    exact hr

lemma canonical {x s : ℝ} (ha : IsLayer none a) (hb : IsLayer none b) (hab : a ≤ b)
    (ht : time a = x) (hu : time b = x+s)
    (h₁ : ∀ z, ¬ Launch X x z) (h₂ : ∀ z, ¬ Launch X (x+s) z) :
    Passage v r a b A B J X ↔ Passage v r (before x) (before (x+s)) A B J X := by
  have e : before x ≤ a := Shells.Intervals.before_le ht.ge
  have f : b ≤ after (x+s) := Shells.Intervals.le_after hu.le
  have g : before x ≤ before (x+s) :=
    Shells.Intervals.before_le ((ht.symm.trans_le (time_mono hab)).trans_eq hu)
  exact (extend_faces (.inl rfl) (.inr (.inl rfl)) ha hb e hab f ht.symm hu h₁
    (by rw [hu]; exact h₂)).trans
    (extend_faces (.inl rfl) (.inr (.inl rfl)) (.inl rfl) (.inl rfl) le_rfl g
      (Variables.before_after _).le rfl rfl h₁ h₂).symm

end TetrominoDeposition.Sh.Upright.Forcing
