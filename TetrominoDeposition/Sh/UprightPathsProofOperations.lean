/-
Le Chen. I10a. The imposed cut has a separate face for each operation. P:sh-bar-count,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofPay

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

open Variables

variable {X : Cell.AxisZ} {o : ZeroOption} {x : ℤ} {z : Option Cell.Tag}

/-- Every possible action in this interval runs from a to b. -/
private def Gap (X : Cell.AxisZ) (o : ZeroOption) (a b : Layer) : Prop :=
  ∀ i u v z, a ≤ u → v ≤ b → Required X o i u v z → u = a ∧ v = b

private lemma due (hg : Gap X o a b) (hp : p.Across X o a b) {d : Decision}
    (hd : d ∈ p.steps) : d.post = b ∧ Required X o p.start a b d.tag := by
  obtain ⟨_,hu,c,hl,h⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨rfl,he⟩ := hg _ _ _ _ (hp.2.1.symm.trans_le hl) (hu.trans_eq hp.2.2) h
  rw [he,← hp.2.1,site_initial hp.1,hp.2.1] at h
  exact ⟨he,h⟩

private lemma passive (hg : Gap X o a b) (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b)
    (hn : ∀ z, ¬ Required X o x a b z) :
    outcomes X o a b x = {(x,0)} := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    have he := List.eq_nil_iff_forall_not_mem.mpr fun _ hd => hn _ (due hg hp hd).2
    rw [finish_delta hp.1]
    simp [he, CuttingPlanarity.delta, pay, Bar.historyReward]
  · rintro (rfl : w = (x,0))
    have h : ∀ u v z, a ≤ u → v ≤ b → ¬ Required X o x u v z := by
      intro u v z hl hu hr
      obtain ⟨rfl,rfl⟩ := hg _ _ _ _ hl hu hr
      exact hn _ hr
    obtain ⟨hp,hs,hf⟩ := idle_valid ha hb hab h
    exact ⟨_,hp,hs,Prod.ext hf.symm (by simp [pay,Bar.historyReward,idle])⟩

private lemma active (hg : Gap X o a b) (hr : Required X o x a b z)
    (hz : ∀ z', Required X o x a b z' → z' = z) :
    outcomes X o a b x =
      {w | ∃ j, Decision.Allowed ⟨b,z,j⟩ ∧
        w = (x+j,(Bar.actionReward ⟨b,z,j⟩ : ℝ)/4)} := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    have hs : p.site a = p.start := hp.2.1 ▸ site_initial hp.1
    obtain ⟨d,hd,he,ht⟩ := hp.1.2.2.2.2.2 a b z hp.2.1.le hp.2.2.symm.le (hs.symm ▸ hr)
    have hl : p.steps = [d] := by
      refine ordered_eq hp.1.2.2.2.1 (by simp [Ordered]) ?_
      intro e
      rw [List.mem_singleton]
      exact ⟨fun h => unique_post hp.1.2.2.2.1 h hd ((due hg hp h).1.trans he.symm),
        fun h => h.symm ▸ hd⟩
    have hd' : Decision.mk b z d.move = d := by rw [← he,← ht]
    refine ⟨d.move,hd'.symm ▸ (hp.1.2.2.2.2.1 d hd).1,?_⟩
    rw [finish_delta hp.1,hd']
    simp [CuttingPlanarity.delta,hl,pay,Bar.historyReward]
  · rintro ⟨j,hj,rfl⟩
    have h : ∀ u v z', a ≤ u → v ≤ b → Required X o x u v z' → v = b ∧ z' = z := by
      intro u v z' hl hu hr'
      obtain ⟨rfl,rfl⟩ := hg _ _ _ _ hl hu hr'
      exact ⟨rfl,hz _ hr'⟩
    obtain ⟨hp,hs,hf⟩ := single_valid hr hj h
    exact ⟨_,hp,hs,Prod.ext hf.symm (by simp [pay,Bar.historyReward,singleAction])⟩

private lemma insertion (X : Cell.AxisZ) (i : Option ℤ) (shift : Bool) (x : ℤ) :
    outcomes X (some (i,shift)) (before 0) between x =
      if i = some x then exits x else {(x,0)} := by
  have hg : Gap X (some (i,shift)) (before 0) between := by
    intro y u v z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
      ⟨_,_,_,_,_⟩|⟨_,_,_,rfl,_⟩
    · exact ⟨by assumption,by assumption⟩
    · exact (between_after.not_ge hu).elim
  split
  next hi =>
    subst i
    have hr : Required X (some (some x,shift)) x (before 0) between (some (x,true)) :=
      .inr (.inl ⟨_,rfl,rfl,rfl,rfl⟩)
    rw [active hg hr (by
      intro z h
      rcases at_zero_action rfl h with ⟨_,_,_,_,he⟩|⟨_,_,h',_⟩
      · exact he
      · exact (before_between.ne h').elim)]
    ext ⟨y,v⟩
    have how (j : ℤ) : Decision.Allowed ⟨between,some (x,true),j⟩ ↔ |j| ≤ 1 := by
      simp [Decision.Allowed,(Cell.cell_data true).2.1,abs_le]
      omega
    have hw (j : ℤ) (hj : Decision.Allowed ⟨between,some (x,true),j⟩) :
        (Bar.actionReward ⟨between,some (x,true),j⟩ : ℝ)/4 =
          if x+j = x then 1 else 3/4 := by
      simp only [Bar.actionReward,table true j hj]
      by_cases h : j = 0 <;> norm_num [h]
    constructor
    · rintro ⟨j,hj,he⟩
      rw [he]
      exact ⟨by simpa using (how j).mp hj,hw j hj⟩
    · rintro ⟨hy,hv⟩
      change |y-x| ≤ 1 at hy
      have hj := (how _).mpr hy
      refine ⟨y-x,hj,?_⟩
      rw [hw _ hj,add_sub_cancel]
      exact Prod.ext rfl hv
  next hi =>
    apply passive hg (before_layer _ _) (.inr (.inr ⟨by simp,rfl⟩)) before_between.le
    intro z h
    rcases at_zero_action rfl h with ⟨_,he,_⟩|⟨_,_,he,_⟩
    · exact hi (congrArg Prod.fst (Option.some.inj he))
    · exact before_between.ne he

private lemma translation (X : Cell.AxisZ) (i : Option ℤ) (shift : Bool) (x : ℤ) :
    outcomes X (some (i,shift)) between (after 0) x = {(if shift then x-1 else x,0)} := by
  have hg : Gap X (some (i,shift)) between (after 0) := by
    intro y u v z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
      ⟨_,_,rfl,_,_⟩|⟨_,_,h₁,h₂,_⟩
    · exact (before_between.not_ge hl).elim
    · exact ⟨h₁,h₂⟩
  cases shift
  · apply passive hg (.inr (.inr ⟨by simp,rfl⟩)) (after_layer _ _) between_after.le
    intro z h
    rcases at_zero_action rfl h with ⟨_,_,he,_⟩|⟨_,he,_⟩
    · exact before_between.ne he.symm
    · cases he
  · have hr : Required X (some (i,true)) x between (after 0) none :=
      .inr (.inr ⟨_,rfl,rfl,rfl,rfl⟩)
    rw [active hg hr (by
      intro z h
      rcases at_zero_action rfl h with ⟨_,_,he,_⟩|⟨_,_,_,_,he⟩
      · exact (before_between.ne he.symm).elim
      · exact he)]
    ext w
    simp [Decision.Allowed,Bar.actionReward,sub_eq_add_neg]

theorem operations : Operations := by
  intro n m _ _ X
  refine ⟨cutting X, fun i s x => ⟨insertion X i s x,translation X i s x⟩,?_⟩
  intro o p hp
  refine ⟨pay_eq hp,fun c hc => ?_⟩
  exact (pay_join _ _).symm.trans (congrArg pay ((cutting X).2.1 p o hp c hc))

end TetrominoDeposition.Sh.Upright.PathProof
