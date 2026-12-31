/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Attained scores and the certificate on
changed clocks. Adapted from Shells.Count.{Moment,Test}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountTarget
public import TetrominoDeposition.Shells.Count.ReadVisit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Visit)

variable {N : ℝ} {X : AxisZ} {f : Rewards} {j : Bool} {h m : ℝ} {p : History}

lemma top_iff : IsGreatest (Scores N X f j) m ↔
    (∃ p, whole N X p ∧ scored (Count.price f j) p m) ∧
      ∀ p s, whole N X p ∧ scored (Count.price f j) p s → s ≤ m :=
  ⟨fun h => ⟨h.1,fun p _ hs => h.2 ⟨p,hs⟩⟩,fun h => ⟨h.1,by
    rintro s ⟨p,hp⟩
    exact h.2 p s hp⟩⟩

lemma near_iff (hm : IsGreatest (Scores N X f j) m) :
    Near N X f j h p ↔ ∃ s, (whole N X p ∧ scored (Count.price f j) p s) ∧ m - s ≤ h := by
  constructor
  · rintro ⟨hp,s,m',hs,hm',he⟩
    exact ⟨s,⟨hp,hs⟩,hm'.unique hm ▸ he⟩
  · rintro ⟨s,⟨hp,hs⟩,he⟩
    exact ⟨hp,s,m,hs,hm,he⟩

lemma centred_eq (v : ℝ) (p : History) : centred v p = pay p - v*p.duration :=
  neg_sub _ _

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay,Bar.historyReward,History.join,add_div]

def DisjointAt (N h t : ℝ) (X : AxisZ) (b : Rewards) : Prop :=
  ∃ p : Bool → History, Early t (p false) (p true) ∧
    ∀ j, Near N X b j h (p j)

def AfterTest (N r B W C : ℝ) (z : Centre) (X : AxisZ) (b : Rewards) : Prop :=
  (∃ p : Bool → History,
    Early (z.1-2*r) (p false) (p true) ∧
    ∀ j, Near N X b j (8*(C*B)) (p j) ∧ Narrow r W C z (p j)) ∧
  ¬ DisjointAt N (8*(C*B)) (z.1+r) X b ∧
  ∀ j p, Near N X b j (8*(C*B)) p → Visit r W z p

variable {Y : Type*} [MeasurableSpace Y]

/-- This reader is independent of the chosen family and agrees at
every regular input, even when the centre is not used in a given sum. -/
def ReadsEvidence (v N r B W C : ℝ) (b : AxisZ × Y → Rewards)
    (E : Centre → Set (AxisZ × Y)) :=
  ∀ z, MeasurableSet (E z) ∧ ∀ w, RegularAxis w.1 →
    (w ∈ E z ↔ Evidence v N r B W C z w.1 (b w))

end TetrominoDeposition.Sh.Upright.Counting
