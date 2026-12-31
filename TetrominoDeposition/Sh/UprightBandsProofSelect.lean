/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Select first by
strict integer threshold, then by code. The choice uses no error parameter. Adapted from
Shells.Interior, BandSelect.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofWrite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Diameter (Region)
open Graphical (test_const test_forall test_imp uniqueAt pick pick_eq measurable_pick)
open Sh.Upright.Bands (Weights Covers mass)

abbrev Entry := ℕ × Code

def rankCode : Code → ℕ := (Encodable.ofCountable Code).encode

lemma rank_injective : Injective rankCode := by
  let := Encodable.ofCountable Code
  exact Encodable.encode_injective

def first (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (e : Entry) : Prop :=
  e.2.test a b v d J e.1 X ∧ ∀ i : Entry, i.2.test a b v d J i.1 X →
    e.1 ≤ i.1 ∧ (i.1 = e.1 → rankCode e.2 ≤ rankCode i.2)

lemma first_meas (a b v d : ℝ) (J : Set ℤ) (e : Entry) :
    MeasurableSet {X | first a b v d J X e} := by
  unfold first
  rw [ofPred_and]
  exact (e.2.test_meas _ _ _ _ _ _).inter (test_forall fun i =>
    test_imp (i.2.test_meas _ _ _ _ _ _) (test_const _))

def select (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) : Weights :=
  pick (first a b v d J X) (fun i => i.2.output a b J X) (0,fun _ => (0,false,0,0))

lemma select_meas (a b v d : ℝ) (J : Set ℤ) : Measurable (select a b v d J) :=
  measurable_pick (first_meas a b v d J) (fun i => i.2.output_meas a b J) measurable_const

lemma select_local (a b v d : ℝ) (J : Set ℤ) :
    (Region.mk a b J).Local (select a b v d J) := by
  intro X Y hx hy h
  have h₁ (l : Code) (k : ℕ) := l.test_local a b v d J k X Y hx hy h
  have h₂ (l : Code) := l.output_local a b J X Y hx hy h
  have he : first a b v d J X = first a b v d J Y := by
    funext e
    simp only [first,h₁]
  simp only [select,he,h₂]

variable {X : AxisZ} {J : Set ℤ} {a b v d : ℝ}

/-- The list assigning one to each input site handles all crossings.
This also works with empty J and with no admissible crossings. -/
lemma face_light (hj : J.Finite) : ∃ k, Light a b v d J X k := by
  let : Fintype J := hj.fintype
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J + 1, Fintype.card J, fun _ => before a, fun j => (e j).1,
    fun _ => 1, fun j => ⟨⟨(e j).2,.inl rfl⟩,zero_le_one⟩,by simp,?_⟩
  intro p hp
  have h := hp.1.1
  have hi := hp.2 (before a) ⟨.inl rfl,h.2.1.le,h.2.1.symm.le.trans h.1.2.2.1⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨_,hi⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    if p.site (before a) = (e j).1 then (1:ℝ) else 0)
    (fun _ _ => by split <;> simp) (Finset.mem_univ j))
  simp [hj]

lemma first_exists (hx : RegularAxis X) (hj : J.Finite) :
    ∃ e : Entry, uniqueAt (first a b v d J X) e := by
  classical
  have hh : ∃ k, ∃ l : Code, l.test a b v d J k X := by
    obtain ⟨k,hk⟩ := face_light (a := a) (b := b) (v := v) (d := d) (X := X) hj
    exact ⟨k,Code.of_light hx hj hk⟩
  let k := Nat.find hh
  have hr : ∃ m, ∃ l : Code, l.test a b v d J k X ∧ rankCode l = m := by
    obtain ⟨l,hl⟩ := Nat.find_spec hh
    exact ⟨_,l,hl,rfl⟩
  obtain ⟨l,hl,he⟩ := Nat.find_spec hr
  have h : first a b v d J X (k,l) := by
    refine ⟨hl,?_⟩
    rintro ⟨i,r⟩ hi
    refine ⟨Nat.find_min' hh ⟨r,hi⟩,?_⟩
    change i = k → rankCode l ≤ rankCode r
    rintro rfl
    exact he.trans_le (Nat.find_min' hr ⟨r,hi,rfl⟩)
  refine ⟨(k,l),h,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := h.2 i hi.1
  obtain ⟨h₃,h₄⟩ := hi.2 _ h.1
  have eq := le_antisymm h₃ h₁
  exact Prod.ext eq (rank_injective (le_antisymm (h₄ eq.symm) (h₂ eq)))

lemma select_spec (hx : RegularAxis X) (hj : J.Finite) :
    Covers a b v d J X (select a b v d J X) ∧
      ∀ k, Light a b v d J X k → mass (select a b v d J X) < k := by
  obtain ⟨e,he⟩ := first_exists (a := a) (b := b) (v := v) (d := d) hx hj
  rw [select,pick_eq _ _ he]
  obtain ⟨hc,hm⟩ := Code.output_spec hx he.1.1
  refine ⟨hc,fun k h => ?_⟩
  obtain ⟨l,hl⟩ := Code.of_light hx hj h
  exact hm.trans_le (Nat.cast_le.mpr (he.1.2 (k,l) hl).1)

lemma mass_meas : Measurable mass :=
  measurable_from_prod_countable_right fun k =>
    Finset.measurable_sum (Finset.range k) fun i _ => (measurable_pi_apply i).snd.snd.snd

end TetrominoDeposition.Shells.Interior.BarBand
