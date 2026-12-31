/-
Le Chen. T:sh-order. Decisions in chronological order. Book, Chapters 13 and 20. The trial law and
the clock schedule are Cell's. The decisions below use the square ancestor. Adapted from
Cell.ChronologyTarget, FillTrials, EarlierSlots, DecisionBits, RespectSlots, TrialCount and
FieldRepresentation.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Past

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}
variable {A D : List Slot}

abbrev Schedule := Cell.chronology

def slotEligible (u : ℝ) (r T : Time) (p : ParentHistory) (K : Bits) (z : Slot) :=
  testCandidate u r (stamp (candidates p.1.1) T z) p K z.1

def slotRule (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot)
    (K : Bits) (z : Slot) : Retention.Rule := fun past =>
  slotEligible u r T p (writeMask J K past.reverse) z

def decision (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) :=
  let K := exteriorMask J (keepMask x)
  Retention.run δ true (J.map (slotRule u r T p J K)) initial (J.map x)

def changedMask (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : Bits :=
  writeMask J (exteriorMask J (keepMask x)) (decision δ u r T p J x).past.reverse

def eligibleCount (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot) (K : Bits) :=
  (J.filter (slotEligible u r T p K)).length

def boxStop (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : ℝ :=
  if 2 ≤ (decision δ u r T p J x).density then 1 else 0

def ordinaryCost (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot)
    (x : TrialField) : ℝ :=
  eligibleCount u r T p J (keepMask x)

def accelerated (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : ParentHistory :=
  maskedHistory p (changedMask δ u r T p J x) true

lemma outside_changed (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (x : TrialField) (hz : z ∉ J) :
    changedMask δ u r T p J x z = keepMask x z := by
  rw [changedMask,write_out hz]
  simp [exteriorMask,hz]

lemma Schedule.rule (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hJ : J = A ++ z :: D) (hout : ∀ i, i ∉ J → L i = K i) (u : ℝ) :
    slotRule u r T p J K z (A.map L).reverse = slotEligible u r T p L z := by
  have hz : z ∈ J := by simp [hJ]
  rw [slotRule,List.reverse_reverse]
  exact pretest_mask hp (h.mask hp hJ hout) (h.time hp hz).2.1.1 u r z.1

lemma decision_respects (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) :
    let y := decision δ u r T p J x
    let K := exteriorMask J (keepMask x)
    respects (y.density < 2) (J.map (slotRule u r T p J K)) [] (J.map x) y.past.reverse := by
  intro y K
  exact (trial_path δ.2.1 δ.2.2 (L:=J.map (slotRule u r T p J K)) (l:=J.map x)
    (by simp)).2.2.2.2.2

lemma read_changes (hd : J.Nodup) (δ : unitInterval) (u : ℝ) (r T : Time)
    (p : ParentHistory) (x : TrialField) :
    J.map (changedMask δ u r T p J x) = (decision δ u r T p J x).past.reverse := by
  apply write_in hd
  simpa only [List.length_map] using respects_len (decision_respects δ u r T p J x)

lemma exterior_changes (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (x : TrialField) (hz : z ∉ J) :
    changedMask δ u r T p J x z = exteriorMask J (keepMask x) z := by
  rw [outside_changed _ _ _ _ _ _ hz]
  simp [exteriorMask,hz]

lemma respected_slots (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hout : ∀ i, i ∉ J → L i = K i) (active : Prop) (hJ : J = A ++ D)
    (hr : respects active (D.map (slotRule u r T p J K)) (A.map L).reverse
      (D.map x) (D.map L)) :
    ∀ z ∈ D, (keepMask x z = true → L z = true) ∧
      (active → extraMask x z = true → slotEligible u r T p L z = true → L z = true) := by
  induction D generalizing A with
  | nil => simp
  | cons j D ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,respects] at hr
    obtain ⟨h₁,h₂,h₃⟩ := hr
    rw [h.rule hp hJ hout] at h₂
    have he : J = (A ++ [j]) ++ D := by simp [hJ]
    have h₄ := ih he (by simpa using h₃)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨h₁,fun ha hb hc => h₂ ha hc hb⟩
    · exact h₄ z hz

lemma keep_changes (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) (z : Slot) :
    let M := changedMask δ u r T p J x
    (z ∉ J → M z = keepMask x z) ∧ (keepMask x z = true → M z = true) ∧
    (boxStop δ u r T p J x = 0 → z ∈ J → extraMask x z = true →
      slotEligible u r T p M z = true → M z = true) := by
  intro M
  have he : z ∉ J → M z = keepMask x z := outside_changed δ u r T p x
  refine ⟨he,?_⟩
  by_cases hz : z ∈ J
  · have hr := decision_respects δ u r T p J x
    dsimp only at hr
    rw [← read_changes h.distinct] at hr
    have hm := respected_slots h hp (L:=M)
      (fun _ ha => exterior_changes δ u r T p x ha) _ (A:=[]) (D:=J) rfl hr z hz
    exact ⟨hm.1,fun hs _ => hm.2 (by simpa [boxStop] using hs)⟩
  · exact ⟨(he hz).trans,fun _ hj => (hz hj).elim⟩

lemma count_slots (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (hJ : J = A ++ D)
    (hout : ∀ i, i ∉ J → keepMask x i = K i)
    (y : State) (hy : y.past = (A.map (keepMask x)).reverse) :
    (Retention.run δ false (D.map (slotRule u r T p J K)) y (D.map x)).eligible =
      y.eligible + eligibleCount u r T p D (keepMask x) := by
  induction D generalizing A y with
  | nil => simp [eligibleCount,Retention.run]
  | cons z D ih =>
    let e := slotRule u r T p J K z
    let y' := advance δ e y (keepMask x z)
    have he : J = (A ++ [z]) ++ D := by simp [hJ]
    have hy' : y'.past = ((A ++ [z]).map (keepMask x)).reverse := by
      simp [y',advance,hy]
    have hr : e y.past = slotEligible u r T p (keepMask x) z := by
      rw [hy]
      exact h.rule hp hJ hout _
    simp only [List.map_cons,Retention.run,Bool.false_and,Bool.or_false]
    refine (ih he y' hy').trans ?_
    change y.eligible + (if e y.past then 1 else 0) + _ = _
    rw [hr]
    cases hc : slotEligible u r T p (keepMask x) z <;>
      simp [eligibleCount,hc]
    omega

lemma ordinary_eligible (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    let K := exteriorMask J (keepMask x)
    (Retention.run δ false (J.map (slotRule u r T p J K)) initial (J.map x)).eligible =
      eligibleCount u r T p J (keepMask x) := by
  intro K
  exact (count_slots h hp δ u (x:=x) (A:=[]) (D:=J) (K:=K) rfl
    (fun _ he => by simp [K,exteriorMask,he]) initial rfl).trans (Nat.zero_add _)

lemma trial_output (hd : J.Nodup) (u : ℝ) (r T : Time)
    (δ : unitInterval) (p : ParentHistory) (x : TrialField) :
    let K := exteriorMask J (keepMask x)
    let O := Retention.run δ false (J.map (slotRule u r T p J K)) initial (J.map x)
    writeMask J K O.past.reverse = keepMask x := by
  intro K O
  have he : O.past.reverse = J.map (keepMask x) := by
    unfold O
    rw [ordinary_bits _ _ (by simp)]
    simp [initial,keepMask,Function.comp_def]
  rw [he]
  exact rewrite_mask hd _

/-- Freeze the exterior bits, then expose the trials in time order.
The cost counts every eligible slot under the ordinary allocation. -/
lemma box_representation (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (G : Bits → ℝ) (hg : ∀ K, 0 ≤ G K) :
    Represents δ J (G ∘ keepMask) (G ∘ changedMask δ u r T p J)
      (fun x => (eligibleCount u r T p J (keepMask x) : ℝ)) (boxStop δ u r T p J) := by
  intro x
  let K := exteriorMask J (keepMask x)
  let L := J.map (slotRule u r T p J K)
  have hl : L.length = J.length := List.length_map _
  refine ⟨L,fun y => G (writeMask J K y.past.reverse),hl,?_⟩
  intro l hn a o y
  have h₁ : exteriorMask J (keepMask y) = K := fill_exterior J x l
  have h₂ : J.map y = l := fill_in h.distinct x l (hn.trans hl)
  have h₃ : decision δ u r T p J y = a := by rw [decision,h₁,h₂]
  have h₄ := trial_output h.distinct u r T δ p y
  have h₅ := ordinary_eligible h hp δ u y
  dsimp only at h₄ h₅
  rw [h₁,h₂] at h₄ h₅
  refine ⟨hg _,congrArg G h₄.symm,?_,congrArg Nat.cast h₅.symm,?_⟩
  · simp only [Function.comp_apply,changedMask,h₁,h₃]
  · simp only [boxStop,h₃]

end TetrominoDeposition.Sh.Meeting.Box
