/-
Le Chen. The gain from sticky launches: in the gap below each sticky visit of the chosen path
count the accepted proposals that repeat the visit. The total length of these gaps is the
waiting time of L:power-waits. Both gains are measurable in the two histories. Book, Chapter
13.
-/
module

public import TetrominoDeposition.Mix.StayGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- The gap below a sticky visit, and an empty stretch for a supported one. -/
def stickyLeg (O : ParentHistory) (r T : Time) (z : Slot) (l : List Slot) : Leg :=
  ⟨z.1,true,O.2 z,if O.1.2 z then lastVisit O r T l else stamp O.1.1 T z,stamp O.1.1 T z⟩

def stickyLegs (O : ParentHistory) (r T : Time) : List Slot → List Leg
  | [] => []
  | z::l => stickyLeg O r T z l :: stickyLegs O r T l

variable {O D A : ParentHistory} {X : Bits} {Λ : Finset ℤ} {u : ℝ} {r s t v T : Time}
  {w : Set Time} {i c : ℤ} {l : List Slot} {α β : unitInterval}

lemma stickyLegs_top (h : gapOrder O r T l) :
    legTop r (stickyLegs O r T l) = lastVisit O r T l := by cases l <;> rfl

lemma stickyLegs_order (h : gapOrder O r T l) : legOrder r (stickyLegs O r T l) := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    refine ⟨ih h.1,?_,?_⟩
    · rw [stickyLegs_top h.1]
      unfold stickyLeg
      dsimp only
      split
      · exact le_rfl
      · exact h.2.le
    · unfold stickyLeg
      dsimp only
      split
      · exact h.2.le
      · exact le_rfl

lemma stickyLegs_rate (h : allowedMarks α β O) (hb : β = 0 ∨ (β:ℝ) = 1/2) (r T : Time)
    (l : List Slot) : legRate α β ((α:ℝ)/2) (stickyLegs O r T l) := by
  induction l with
  | nil => exact fun _ hg => absurd hg List.not_mem_nil
  | cons z l ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · have hβ : (1:ℝ)/2 ≤ bitMass β (O.2 z) := by
        rcases hb with rfl|hb
        · rw [h.2 rfl z]; norm_num [bitMass]
        · unfold bitMass; split <;> linarith
      change (α:ℝ)/2 ≤ bitMass α true * bitMass β (O.2 z)
      rw [show bitMass α true = (α:ℝ) from ite_eq_left rfl]
      nlinarith [α.2.1]
    exact ih g hg

lemma stickyLegs_total (O D : ParentHistory) (X : Bits) (r T : Time) (l : List Slot) :
    legTotal D X (stickyLegs O r T l) ≤ repeats O D X r T l := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    refine Nat.add_le_add ?_ ih
    unfold legHits stickyLeg repeatsAt
    dsimp only
    cases h : O.1.2 z
    · simp
    · simp

/-- The proposals on a leg, when its ends and its test depend on the two histories. -/
lemma hits_read (i : ℤ) {K : RepeatInput → Bool × Bool} {f g : RepeatInput → Time}
    (hK : Measurable K) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a : RepeatInput =>
      legHits ⟨i,(K a).1,(K a).2,f a,g a⟩ (rightHistory a.1.2) a.2 := by
  classical
  have h₁ : Measurable fun a : RepeatInput => a.1.2.1.1 i := measurable_fst.snd.fst.fst.eval
  have hs {k : RepeatInput → Time} (hk : Measurable k) :
      Measurable fun a : RepeatInput => (rightHistory a.1.2).1.1 i (k a) :=
    right_meas.comp (h₁.prodMk hk)
  have hq (e d : Bool) (j : ℕ) : MeasurableSet {a : RepeatInput | a.1.2.1.2 (i,j) = e ∧
      a.1.2.2 (i,j) = d ∧ a.2 (i,j) = true} :=
    (measurableSet_eq_fun measurable_fst.snd.fst.snd.eval measurable_const).inter
      ((measurableSet_eq_fun measurable_fst.snd.snd.eval measurable_const).inter
        (measurableSet_eq_fun measurable_snd.eval measurable_const))
  have hc (e d : Bool) (I : Finset ℕ) : Measurable fun a : RepeatInput => (I.filter fun j =>
      a.1.2.1.2 (i,j) = e ∧ a.1.2.2 (i,j) = d ∧ a.2 (i,j) = true).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_fun_sum I fun j _ =>
      Measurable.ite (hq e d j) measurable_const measurable_const
  have hm : Measurable fun a : ((Bool × Bool) × ℕ × ℕ) × RepeatInput =>
      ((Finset.Ico a.1.2.1 a.1.2.2).filter fun j => a.2.1.2.1.2 (i,j) = a.1.1.1 ∧
        a.2.1.2.2 (i,j) = a.1.1.2 ∧ a.2.2 (i,j) = true).card :=
    measurable_from_prod_countable_right fun x => hc x.1.1 x.1.2 (Finset.Ico x.2.1 x.2.2)
  exact hm.comp ((hK.prodMk ((hs hf).prodMk (hs hg))).prodMk measurable_id)

lemma stamp_read (T : Time) (z : Slot) :
    Measurable fun a : RepeatInput => stamp a.1.1.1.1 T z :=
  (stamp_measurable measurable_fst.fst T z).comp measurable_fst.fst

lemma sticky_read (r T : Time) (l : List Slot) : Measurable fun a : RepeatInput =>
    legTotal (rightHistory a.1.2) a.2 (stickyLegs a.1.1 r T l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have hb : Measurable fun a : RepeatInput => a.1.1.1.2 z := measurable_fst.fst.fst.snd.eval
    refine Measurable.add (hits_read z.1 (K:=fun a => (true,a.1.1.2 z))
      (f:=fun a => if a.1.1.1.2 z then lastVisit a.1.1 r T l else stamp a.1.1.1.1 T z)
      (measurable_const.prodMk measurable_fst.fst.snd.eval) ?_ (stamp_read T z)) ih
    exact Measurable.ite (measurableSet_eq_fun hb measurable_const)
      ((lastVisit_meas r T l).comp measurable_fst.fst) (stamp_read T z)

lemma stay_read (r T : Time) (l : List Slot) {f : RepeatInput → Time} (hf : Measurable f) :
    Measurable fun a : RepeatInput =>
      legTotal (rightHistory a.1.2) a.2 (stayLegs a.1.1 r T (f a) l) := by
  induction l generalizing f with
  | nil => exact (hits_read 0 (K:=fun _ => (false,false)) measurable_const measurable_const
      hf).add measurable_const
  | cons z l ih => exact (hits_read z.1 (K:=fun _ => (false,false)) measurable_const
      (stamp_read T z) hf).add (ih (stamp_read T z))

/-- Read the word of visits first, then the gain. -/
lemma visit_read {F : List Slot → RepeatInput → ℕ} (hF : ∀ l, Measurable (F l))
    (u : ℝ) (r T : Time) (i : ℤ) :
    Measurable fun a : RepeatInput => F (readVisits u r T i a.1.1) a := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (readVisits u r T i) := measurable_to_countable' (readVisits_fiber u r T i)
  have hg : Measurable fun a : List Slot × RepeatInput => F a.1 a.2 :=
    measurable_from_prod_countable_right hF
  exact hg.comp ((hm.comp measurable_fst.fst).prodMk measurable_id)

def waitGain (u : ℝ) (r T : Time) (i : ℤ) (a : RepeatInput) : ℕ :=
  legTotal (rightHistory a.1.2) a.2 (stickyLegs a.1.1 r T (readVisits u r T i a.1.1))

def stayGain (u : ℝ) (r T : Time) (i : ℤ) (a : RepeatInput) : ℕ :=
  legTotal (rightHistory a.1.2) a.2 (stayLegs a.1.1 r T T (readVisits u r T i a.1.1))

lemma waitGain_meas (u : ℝ) (r T : Time) (i : ℤ) : Measurable (waitGain u r T i) :=
  visit_read (sticky_read r T) u r T i

lemma stayGain_meas (u : ℝ) (r T : Time) (i : ℤ) : Measurable (stayGain u r T i) :=
  visit_read (fun l => stay_read r T l measurable_const) u r T i

/-- The total length of the gaps below the sticky visits of the path from i. -/
def waits (u : ℝ) (r T : Time) (i : ℤ) (O : ParentHistory) : Time :=
  legLength (stickyLegs O r T (readVisits u r T i O))

lemma stickyLength_meas (r T : Time) (l : List Slot) :
    Measurable fun O : ParentHistory => legLength (stickyLegs O r T l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have hs : Measurable fun O : ParentHistory => stamp O.1.1 T z :=
      stamp_measurable measurable_fst.fst T z
    have hb : Measurable fun O : ParentHistory => O.1.2 z := measurable_fst.snd.eval
    exact (hs.sub (Measurable.ite (measurableSet_eq_fun hb measurable_const)
      (lastVisit_meas r T l) hs)).add ih

lemma waits_meas (u : ℝ) (r T : Time) (i : ℤ) : Measurable (waits u r T i) := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (readVisits u r T i) := measurable_to_countable' (readVisits_fiber u r T i)
  have hg : Measurable fun a : List Slot × ParentHistory => legLength (stickyLegs a.2 r T a.1) :=
    measurable_from_prod_countable_right (stickyLength_meas r T)
  exact hg.comp (hm.prodMk measurable_id)

end TetrominoDeposition.Mix
