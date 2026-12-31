/-
Le Chen. T:sh-order. Counting the launches in a marked gap. Book, Chapters 13 and 20. Adapted from
Cell.GapChoice, CountAwards and VisitAward, with a point reward on all three inputs and no test of
type or priority.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

variable {O A D p q : Counts} {u : ℝ} {r v s t T a b : Time} {w : Set Time}
  {y i j c : ℤ} {z : Slot} {l m : List Slot} {Λ : Finset ℤ} {X : Bits}

/-- Comparison requires no acceptance after the stopping time. The
stronger condition below is used on the shorter, active interval. -/
structure Accept (u : ℝ) (r T : Time) (Λ : Finset ℤ) (O A D : Counts) (X : Bits) : Prop
    extends Extension u r T O A where
  discarded : good D
  separate : ∀ i v, v ≤ T → ring O i v → ¬ring D i v
  accepts : ∀ i ∈ Λ, ∀ a ∈ Ioc r T, ring D i a → X (slotAt D i a) = true →
    anchorEligible u r a O i → ring A i a

lemma accept_to_stop {σ : Time} (ho : good O) (ha : good A) (hd : good D)
    (hr : r ≤ σ) (ht : σ ≤ T) (h : AnchorAcceleration Λ u r σ T O D A X) :
    Accept u r σ Λ O A D X := by
  have e := extension ho ha (hr.trans ht) h
  have restr : Ioc r σ ⊆ Ioc r T := Ioc_subset_Ioc_right ht
  refine ⟨⟨ho,ha,e.start,fun i v hv => e.keep i v (restr hv),
    fun i v hv => e.extra i v (restr hv)⟩,hd,fun i v hv => h.1 v (hv.trans ht) i i,?_⟩
  intro i hi a hav ha hx he
  exact (h.2 a (restr hav).2 i).mpr (Or.inr ⟨hav,hi,ha,hx,e.eligible (restr hav) he⟩)

lemma gap_test (ho : good O) (ha : a ∈ Ioo s v)
    (hc : c = anchorOffset u v O i)
    (hq : ∀ b ∈ Ioo s v, ¬ring O (i+c) b)
    (hm : anchorAncestor u r s O (i+c) = 0) :
    anchorEligible u r a O i := by
  have hqa (b) (hb : b ∈ Ioo s a) := hq b ⟨hb.1,hb.2.trans ha.2⟩
  have hj : preRow u O a i c = preRow u O v i c :=
    (height_before ho u ha.1 hqa).symm.trans (height_before ho u (ha.1.trans ha.2) hq)
  have he : anchorOffset u a O i = c := by
    apply Eq.trans _ hc.symm
    apply stable_choice (preRow u O a i) (preRow u O v i)
    · intro j _
      exact ((height_mono ho u (i+j)).leftLim_le le_rfl).trans (le_pre ho u _ ha.2)
    rw [hc] at hj
    exact hj
  change oldRoot u r a O (i+anchorOffset u a O i) = 0
  rw [he,root_before ho u r ha.1 hqa,hm]

lemma Accept.match_time (h : Accept u r T Λ O A D X)
    (hi : i ∈ Λ) (hs : r ≤ s) (hv : v ≤ T) (hr : ring O i v)
    (hz : z = slotAt O i v)
    (hc : c = anchorOffset u v O i)
    (hq : ∀ b ∈ Ioo s v, ¬ring O (i+c) b)
    (hm : anchorAncestor u r s O (i+c) = 0)
    (k : ℕ) (hk : k ∈ matchSet (anchorHistory O) (anchorHistory D) X z s v) :
    let a := arrival D i v k
    a ∈ Ioo s v ∧ ring A i a := by
  intro a
  obtain ⟨hk',_,_,hx⟩ := Finset.mem_filter.mp hk
  have hz' : z.1 = i := congrArg Prod.fst hz
  rw [hz'] at hk' hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk'
  obtain ⟨ha,hk''⟩ := arrival_spec h.discarded.1 hu
  have hav : a < v :=
    lt_of_le_of_ne (arrival_horizon _ _ _ _) fun eq => h.separate i v hv hr (eq ▸ ha)
  have hat : a ∈ Ioo s v := ⟨before_arrival h.discarded.1 hu hl,hav⟩
  have hs' : slotAt D i a = (i,k) := Prod.ext rfl hk''
  have hb := h.accepts i hi a ⟨hs.trans_lt hat.1,hav.le.trans hv⟩ ha
  rw [hs'] at hb
  exact ⟨hat,hb hx (gap_test h.ordinary hat hc hq hm)⟩

/-- Use the chosen input at the earliest matching launch, then stay
until and including the ordinary launch at v. -/
lemma count_awards (ha : good A) (u : ℝ) (hc : c ∈ readers (cell true))
    (f : ℕ → Time) (F : Finset ℕ) (hf : StrictMonoOn f (F : Set ℕ))
    (hsv : s < v) (hr : ring A i v)
    (hk : ∀ k ∈ F, f k ∈ Ioo s v ∧ ring A i (f k)) :
    height u A s (i+c) + 1 + (F.card : ℝ) ≤ height u A v i := by
  induction F using Finset.induction_on_max generalizing v with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,add_zero]
    exact (add_le_add_left (le_pre ha u _ hsv) _).trans (height_offer ha hr u hc)
  | insert k F hlt ih =>
    have hkm : k ∈ insert k F := Finset.mem_insert_self _ _
    have hsub : (F : Set ℕ) ⊆ ↑(insert k F : Finset ℕ) := fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨hkv,hkr⟩ := hk k hkm
    have h₁ := ih (hf.mono hsub) hkv.1 hkr (fun j hj =>
      let h := hk j (hsub hj)
      ⟨⟨h.1.1,hf (hsub hj) hkm (hlt _ hj)⟩,h.2⟩)
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hlt k h)),
      Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (add_le_add_left (h₁.trans (le_pre ha u _ hkv.2)) _).trans (height_stay ha hr u)

lemma Accept.awards (h : Accept u r T Λ O A D X)
    (hi : i ∈ Λ) (hs : r ≤ s) (hsv : s < v) (hv : v ≤ T) (hr : ring O i v)
    (hz : z = slotAt O i v)
    (hc : c = anchorOffset u v O i)
    (hq : ∀ b ∈ Ioo s v, ¬ring O (i+c) b)
    (hm : anchorAncestor u r s O (i+c) = 0) :
    height u A s (i+c) + 1 + (repeatsAt (anchorHistory O) (anchorHistory D) X z s v : ℝ) ≤
      height u A v i := by
  have ha := h.keep i v ⟨hs.trans_lt hsv,hv⟩ hr
  have ht : c ∈ readers (cell true) := by rw [hc]; exact choice_mem (preRow u O v i)
  refine count_awards h.faster u ht (arrival D i v) (matchSet (anchorHistory O) (anchorHistory D) X z s v)
    ?_ hsv ha (h.match_time hi hs hv hr hz hc hq hm)
  intro j _ k hk hjk
  have hk' := (Finset.mem_Ico.mp (Finset.mem_filter.mp
    (show k ∈ matchSet (anchorHistory O) (anchorHistory D) X z s v from hk)).1).2
  rw [hz] at hk'
  exact arrival_order h.discarded.1 hjk hk'

lemma last_value (ho : good O) (hv : v ∈ Ioc r t)
    (hr : ring O i v) (hl : ∀ a ∈ Ioc r t, ring O i a → a ≤ v)
    (hc : c = anchorOffset u v O i)
    (hsv : s < v) (hq : ∀ b ∈ Ioo s v, ¬ring O (i+c) b) :
    height u O t i = height u O s (i+c) + 1 ∧
      anchorAncestor u r t O i = anchorAncestor u r s O (i+c) := by
  have h (a) (ha : a ∈ Ioc v t) (hb : ring O i a) :=
    ha.1.not_ge (hl a ⟨hv.1.trans ha.1,ha.2⟩ hb)
  have hf : height u O v i = preRow u O v i c + 1 := by
    rw [hc]
    exact height_jump ho hr u
  have hg := root_ring ho u hv.1 hr
  rw [← hc] at hg
  rw [← height_quiet ho u hv.2 h,quiet_root ho u r hv.2 h,hg,
    root_before ho u r hsv hq,hf,preRow,← height_before ho u hsv hq]
  exact ⟨rfl,rfl⟩

lemma Accept.gain (h : Accept u r T Λ O A D X) (ht : t ∈ Icc r T)
    (hm : anchorAncestor u r t O i = 0) (hl : anchorVisits u O (Ioc r t) i l)
    (hb : ∀ z ∈ l, z.1 ∈ Λ) :
    height u O t i + repeats (anchorHistory O) (anchorHistory D) X r t l ≤ height u A t i := by
  induction l generalizing t i with
  | nil => simpa only [repeats,Nat.cast_zero,add_zero] using (h.toExtension.compare ht i).1
  | cons z l ih =>
    obtain ⟨v,hv,hr,ht',rfl,hl⟩ := hl
    rw [gap_window hv.2] at hl
    let z := slotAt O i v
    let c := anchorOffset u v O i
    let a := lastVisit (anchorHistory O) r t l
    obtain ⟨ha,hq,hl'⟩ := trace_gap h.ordinary hv.1 hv.2 hl
    obtain ⟨he,h₀⟩ := last_value h.ordinary hv hr ht' (c:=c) rfl ha.2 hq
    have hm' := h₀.symm.trans hm
    have h₁ := ih ⟨ha.1,ha.2.le.trans (hv.2.trans ht.2)⟩ hm' hl'
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have h₂ := h.awards (hb z (by simp [z])) ha.1 ha.2 (hv.2.trans ht.2)
      hr (z:=z) rfl (c:=c) rfl hq hm'
    have hz : stamp (anchorHistory O).1.1 t z = v := (arrival_of_ring h.ordinary.1 hr hv.2).2
    have hw : Ioc r a ⊆ Iic a := fun _ h => h.2
    have hg := count_horizon h.ordinary hw hl' (ha.2.le.trans hv.2) D X r
    change height u O t i + repeats (anchorHistory O) (anchorHistory D) X r t (z :: l) ≤ _
    rw [he,repeats,hz,hg,Nat.cast_add]
    apply le_trans _ (height_mono h.faster u i hv.2)
    refine le_trans ?_ h₂
    rw [add_comm (repeatsAt _ _ _ _ _ _ : ℝ),← add_assoc,add_right_comm (height u O _ _)]
    exact add_le_add_left (add_le_add_left h₁ _) _

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

theorem anchorRepeatGain : AnchorRepeatGain := by
  intro Λ u r σ T hr ht n d a X hn hd ha h t hrt y
  have hg := (Meeting.extension hn ha (hr.trans ht) h).compare hrt y
  refine ⟨hg.1,hg.2,?_⟩
  intro hσ hm l hl hb
  exact (Meeting.accept_to_stop hn ha hd hr ht h).gain ⟨hrt.1,hσ⟩ hm hl hb

theorem anchorPathRepeats : AnchorPathRepeats := ⟨anchorRepeatReaders, anchorRepeatGain⟩

end TetrominoDeposition.Sh
