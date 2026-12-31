/-
Le Chen. T:sh-order. Realized extra launches and acceptance before stopping. Book,
Chapters 13 and 20. Adapted from Cell.ExtraTrials, MasksAgree, ExtraMark and AcceptRepeats.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Trials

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

variable {M : Bits} {t : Time} {F G : List Slot}

/-- A ring added by the stopped rule has a positive test against
the actual changed history, including on runs that later stop. -/
lemma extra_suffix (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hout : ∀ i, i ∉ J → M i = K i) (hJ : J = F ++ G)
    (s : State) (hs : s.past = (F.map M).reverse)
    (hr : (Retention.run δ true (G.map (slotRule u r T p J K)) s (G.map x)).past.reverse =
      J.map M) :
    ∀ z ∈ G, keepMask x z = false → M z = true → slotEligible u r T p M z = true := by
  induction G generalizing F s with
  | nil => simp
  | cons j G ih =>
    let E := slotRule u r T p J K
    let b := (x j).1 || (true && active (E j) s && (x j).2)
    let s' := advance δ (E j) s b
    change (Retention.run δ true (G.map E) s' (G.map x)).past.reverse = _ at hr
    have hb : b = M j := by
      obtain ⟨ys,hy,_⟩ := respects_path (δ:ℝ) s' (L:=G.map E) (l:=G.map x) (by simp)
      have he := hy.symm.trans hr
      simp [s',advance,hs,hJ] at he
      exact he.1
    have he : J = (F ++ [j]) ++ G := by simp [hJ]
    have hs' : s'.past = ((F ++ [j]).map M).reverse := by simp [s',advance,hb,hs]
    intro z hz hk hm
    rcases List.mem_cons.mp hz with rfl | hz
    · change (x z).1 = false at hk
      have ht : E z s.past = true := by
        have := hb.trans hm
        simp [b,hk,active] at this
        exact this.1.1
      rw [hs] at ht
      exact (h.rule hp hJ hout u).symm.trans ht
    exact ih he s' hs' hr z hz hk hm

lemma extra_eligible (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hk : keepMask x z = false) (hm : changedMask δ u r T p J x z = true) :
    z ∈ J ∧ slotEligible u r T p (changedMask δ u r T p J x) z = true := by
  have hz : z ∈ J := by
    by_contra hn
    rw [outside_changed δ u r T p x hn,hk] at hm
    contradiction
  refine ⟨hz,?_⟩
  exact extra_suffix (F:=[]) (G:=J) (δ:=δ) (x:=x) (u:=u)
    (M:=changedMask δ u r T p J x) (K:=exteriorMask J (keepMask x)) h hp
    (fun _ hn => exterior_changes δ u r T p x hn) rfl initial rfl
    (read_changes h.distinct δ u r T p x).symm z hz hk hm

lemma early_equal (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField)
    (ht : t ≤ r) (hr : ring (candidates p.1.1) i t) :
    let z := slotAt (candidates p.1.1) i t
    changedMask δ u r T p J x z = keepMask x z := by
  intro z
  refine outside_changed _ _ _ _ _ _ ?_
  intro hz
  have hT := (h.time hp hz).1
  have he : stamp (candidates p.1.1) T z = t :=
    (arrival_of_ring (candidates_good hp).1 hr (ht.trans (hT.1.le.trans hT.2))).2
  exact hT.1.not_ge (he.trans_le ht)

lemma coupled_clocks (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    Extension u r T (maskedHistory p (keepMask x) true).1.1
      (accelerated δ u r T p J x).1.1 := by
  let K := keepMask x
  let M := changedMask δ u r T p J x
  have ho := masked_good (p:=p) hp K true
  have ha := masked_good (p:=p) hp M true
  refine ⟨ho,ha,height_congr ho ha u r ?_,?_,?_⟩
  · intro j v hv
    change ring (portion true p.1.1 K) j v ↔ ring (portion true p.1.1 M) j v
    rw [portion,portion,stream_ring (candidates_good hp).1,stream_ring (candidates_good hp).1]
    exact and_congr_right fun hr => by
      rw [show M (j,_) = K (j,_) from early_equal h hp δ u x hv hr]
  · intro i t _ hO
    obtain ⟨hr,hk⟩ := (stream_ring (candidates_good hp).1 K true).mp hO
    exact (stream_ring (candidates_good hp).1 M true).mpr
      ⟨hr,(keep_changes h hp δ u x _).2.1 hk⟩
  · intro i t ht hA hO
    obtain ⟨hr,hm⟩ := (stream_ring (candidates_good hp).1 M true).mp hA
    let z := slotAt (candidates p.1.1) i t
    have hk : K z = false := Bool.eq_false_iff.mpr fun hk =>
      hO ((stream_ring (candidates_good hp).1 K true).mpr ⟨hr,hk⟩)
    have he := (extra_eligible (x:=x) (δ:=δ) (u:=u) h hp hk hm).2
    have ht' : stamp (candidates p.1.1) T z = t :=
      (arrival_of_ring (candidates_good hp).1 hr ht.2).2
    rw [slotEligible,ht'] at he
    exact (tested_ancestor (H:=p) (K:=M) hp u ht.1 hA).mp he

/-- If the price did not stop the schedule, every successful
proposal eligible in the ordinary history was accepted. -/
lemma accept_repeats (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hs : boxStop δ u r T p J x = 0) :
    Accept u r T Λ (maskedHistory p (keepMask x) true).1.1
      (accelerated δ u r T p J x).1.1 (maskedHistory p (keepMask x) false).1.1
      (compress (keepMask x) false (extraMask x)) := by
  let K := keepMask x
  let M := changedMask δ u r T p J x
  have hg := (candidates_good hp).1
  have he := coupled_clocks h hp δ u x
  refine ⟨he,masked_good (p:=p) hp K false,?_,?_⟩
  · intro j a _ ho hd
    have h₁ := (stream_ring hg K true).mp ho
    have h₂ := (stream_ring hg K false).mp hd
    exact (show true ≠ false by decide) (h₁.2.symm.trans h₂.2)
  intro j hj a ha hd hx ht
  have hr := ((stream_ring hg K false).mp hd).1
  let q := slotAt (candidates p.1.1) j a
  let z := slotAt (portion false p.1.1 K) j a
  have hm : compress K false (extraMask x) z = extraMask x q :=
    streamMarks.2.1 _ hp K false (extraMask x) j a hd
  have ha' : stamp (candidates p.1.1) T q = a := (arrival_of_ring hg hr ha.2).2
  have hc : slotEligible u r T p M q = true := by
    rw [slotEligible,ha']
    exact eligible_iff.mpr (he.eligible ha ht)
  have hb := (keep_changes h hp δ u x q).2.2 hs (h.contains hp hj ha hr)
    (hm.symm.trans hx) hc
  exact (stream_ring hg M true).mpr ⟨hr,hb⟩

end TetrominoDeposition.Sh.Meeting.Box
