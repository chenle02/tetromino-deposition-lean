/-
Le Chen. Steps 2 to 4 of L:mix-n-g02 in one box: the change of colour
near a tie, its time, and the failure of the wait after it, as events of the ordinary rows.
The failure is read on the field without the change, at sites of the box. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieChange
public import TetrominoDeposition.Mix.NearTieRow
public import TetrominoDeposition.Cell.IncrementPricesEvent
public import TetrominoDeposition.Cell.IncrementPricesDelete

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition

namespace NearTie

open scoped Classical

variable {n n' : Counts} {B B' : Bits} {r s t Δ : Time} {y : ℤ} {b g : ℝ} {Λ : Finset ℤ} {q : ℕ}
  {α : unitInterval}

/-! ### The change in a box -/

/-- At the price b, within g of a tie, the launch p.2.1 is the change of colour, after r. -/
def isChange (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (r t : Time) (n : Counts) (B : Bits)
    (p : Split) : Prop :=
  schedule n Λ 0 t (p.1 ++ p.2.1::p.2.2) ∧
  (changes y b (letters B p.1) (p.2.1.1,B p.2.1) (letters B p.2.2) ∧
    |flat (letters B p.1 ++ (p.2.1.1,B p.2.1)::letters B p.2.2) 0 -
      (flat (letters B p.1 ++ (p.2.1.1,B p.2.1)::letters B p.2.2) y + b)| ≤ g) ∧
  r < stamp n t p.2.1

lemma isChange.unique {p p' : Split} (h : isChange Λ y b g r t n B p)
    (h' : isChange Λ y b g r t n B p') : p = p' := by
  have e := h.1.unique h'.1
  have el := congrArg (letters B) e
  rw [letters_split, letters_split] at el
  obtain ⟨e₁,_,_⟩ := h.2.1.1.unique h'.2.1.1 el
  have hl : p.1.length = p'.1.length := by
    have := congrArg List.length e₁
    simpa only [Competition.letters, List.length_map] using this
  obtain ⟨g₁,g₂⟩ := List.append_inj e hl
  obtain ⟨g₃,g₄⟩ := List.cons.inj g₂
  exact Prod.ext g₁ (Prod.ext g₃ g₄)

lemma isChange.sites {p : Split} (h : isChange Λ y b g r t n B p) :
    (∀ k ∈ p.1, k.1 ∈ Λ) ∧ p.2.1.1 ∈ Λ ∧ ∀ k ∈ p.2.2, k.1 ∈ Λ :=
  ⟨fun k hk => ((h.1.1 k).1 (List.mem_append_left _ hk)).1,
    ((h.1.1 _).1 (List.mem_append_right _ List.mem_cons_self)).1,
    fun k hk => ((h.1.1 k).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hk))).1⟩

/-- Only the rows of the box are read. -/
lemma isChange.congr (hn : ∀ i ∈ Λ, n i = n' i) (hB : ∀ k : Key, k.1 ∈ Λ → B k = B' k)
    {p : Split} (h : isChange Λ y b g r t n B p) :
    isChange Λ y b g r t n' B' p ∧ letters B p.1 = letters B' p.1 ∧
      stamp n t p.2.1 = stamp n' t p.2.1 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.sites
  have e₁ := letters_congr (B:=B) (B':=B') fun k hk => hB k (h₁ k hk)
  have e₂ := hB _ h₂
  have e₃ := letters_congr (B:=B) (B':=B') fun k hk => hB k (h₃ k hk)
  have e₄ := stamp_congr (z := p.2.1) (hn _ h₂) t
  refine ⟨⟨schedule_congr hn h.1,?_,e₄ ▸ h.2.2⟩,e₁,e₄⟩
  rw [← e₁, ← e₂, ← e₃]
  exact h.2.1

lemma isChange_set (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (r t : Time) (p : Split) :
    MeasurableSet {x : Counts × Bits | isChange Λ y b g r t x.1 x.2 p} :=
  (measurable_fst (schedule_set Λ t _)).inter
    ((measurable_snd (marks_set p fun U e V => changes y b U (p.2.1.1,e) V ∧
      |flat (U ++ (p.2.1.1,e)::V) 0 - (flat (U ++ (p.2.1.1,e)::V) y + b)| ≤ g)).inter
      (measurableSet_lt measurable_const ((stamp_meas t p.2.1).comp measurable_fst)))

/-! ### The failure of the wait -/

/-- The S count at the site i leaves its mean, tested at rational times of the first half of the
wait; for α ≥ 1/2 there is an S launch in the wait. -/
def noiseRead (α : unitInterval) (Δ : Time) (i : ℤ) (z : ClockField × Time) : Prop :=
  if 1/2 ≤ (α : ℝ) then readCount (z.2-Δ,z.1 (i,false)) ≠ readCount (z.2,z.1 (i,false))
  else ∃ ρ : {ρ : ℚ // 0 ≤ ρ ∧ ρ ≤ 1}, 4 < |√(α:ℝ) * ((readCount (z.2,z.1 (i,false)) : ℝ) -
    readCount (z.2-(ρ.1:ℝ).toNNReal*(Δ/2),z.1 (i,false))) -
      √(α:ℝ) * (1-α) * ((ρ.1:ℝ) * (Δ/2))|

/-- One of the tests of `waitFails` at the cut k fails at a site of the box. -/
def failRead (α : unitInterval) (Δ : Time) (Λ : Finset ℤ) (k : ℤ) (z : ClockField × Time) :
    Prop :=
  ∃ i : {i // i ∈ Λ}, (|i.1 - k| ≤ 4 ∧
      readCount (z.2-Δ,z.1 (i.1,true)) ≠ readCount (z.2,z.1 (i.1,true))) ∨
    ((i.1 = k ∨ i.1 = k+1) ∧ noiseRead α Δ i.1 z)

lemma count_meas (p : Tag) {f : ClockField × Time → Time} (hf : Measurable f) :
    Measurable fun z : ClockField × Time => readCount (f z,z.1 p) :=
  readCount_meas.comp (hf.prodMk ((measurable_pi_apply p).comp measurable_fst))

lemma noiseRead_set (α : unitInterval) (Δ : Time) (i : ℤ) :
    MeasurableSet {z | noiseRead α Δ i z} := by
  unfold noiseRead
  split_ifs
  · exact (measurableSet_eq_fun (count_meas _ (measurable_snd.sub_const Δ))
      (count_meas _ measurable_snd)).compl
  · simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun ρ => ?_
    have r {f : ClockField × Time → ℕ} (hf : Measurable f) : Measurable fun z => (f z : ℝ) :=
      (Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp hf
    have m1 := r (count_meas (i,false) measurable_snd)
    have m2 := r (count_meas (i,false) (measurable_snd.sub_const ((ρ.1:ℝ).toNNReal*(Δ/2))))
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (((m1.sub m2).const_mul _).sub_const _))

lemma failRead_set (α : unitInterval) (Δ : Time) (Λ : Finset ℤ) (k : ℤ) :
    MeasurableSet {z | failRead α Δ Λ k z} := by
  simp only [failRead, ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have a : MeasurableSet {z : ClockField × Time |
      readCount (z.2-Δ,z.1 (i.1,true)) ≠ readCount (z.2,z.1 (i.1,true))} :=
    (measurableSet_eq_fun (count_meas _ (measurable_snd.sub_const Δ))
      (count_meas _ measurable_snd)).compl
  have c (p : Prop) : MeasurableSet {_z : ClockField × Time | p} := MeasurableSet.const p
  exact ((c (|i.1 - k| ≤ 4)).inter a).union
    ((c (i.1 = k ∨ i.1 = k+1)).inter (noiseRead_set α Δ i.1))

/-- Fields that agree on the box fail together. -/
lemma failRead_congr {x x' : ClockField} (h : ∀ p : Tag, p.1 ∈ Λ → x p = x' p) (k : ℤ) :
    failRead α Δ Λ k (x,s) ↔ failRead α Δ Λ k (x',s) := by
  refine exists_congr fun i => ?_
  simp only [noiseRead, h (i.1,true) i.2, h (i.1,false) i.2]

/-- The field without the change. -/
def without (n : Counts) (B : Bits) (t : Time) (z : Key) : ClockField × Time :=
  (removeAt (z.1,true) (stamp n t z) (fieldOf n B),stamp n t z)

/-! ### Events of the box rows -/

def changeSet (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) : Set (BoxRows q) :=
  {x | ∃ p, isChange (Finset.Icc (-q : ℤ) q) y b g r t (fill x).1 (fill x).2 p}

/-- The change, with a wait that fails. -/
def failSet (α : unitInterval) (Δ : Time) (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) :
    Set (BoxRows q) :=
  {x | ∃ p, isChange (Finset.Icc (-q : ℤ) q) y b g r t (fill x).1 (fill x).2 p ∧
    failRead α Δ (Finset.Icc (-q : ℤ) q) (oldCut y b (letters (fill x).2 p.1))
      (without (fill x).1 (fill x).2 t p.2.1)}

/-- The time of the change; zero if there is none. -/
def changeTime (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) (x : BoxRows q) : Time :=
  if h : ∃ p, isChange (Finset.Icc (-q : ℤ) q) y b g r t (fill x).1 (fill x).2 p then
    stamp (fill x).1 t h.choose.2.1 else 0

lemma changeTime_eq {x : BoxRows q} {p : Split}
    (h : isChange (Finset.Icc (-q : ℤ) q) y b g r t (fill x).1 (fill x).2 p) :
    changeTime q y b g r t x = stamp (fill x).1 t p.2.1 := by
  have hx : ∃ p, isChange (Finset.Icc (-q : ℤ) q) y b g r t (fill x).1 (fill x).2 p := ⟨p,h⟩
  rw [changeTime, dite_eq_left hx, hx.choose_spec.unique h]

lemma changeSet_meas (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) :
    MeasurableSet (changeSet q y b g r t) := by
  simp only [changeSet, ofPred_exists]
  exact MeasurableSet.iUnion fun p => fill_meas (isChange_set _ y b g r t p)

lemma field_meas : Measurable fun x : Counts × Bits => fieldOf x.1 x.2 := by
  exact Measurable.of_eval fun p => (stream_measurable p.2).eval

lemma without_meas (t : Time) (z : Key) :
    Measurable fun x : Counts × Bits => without x.1 x.2 t z := by
  have h : Measurable fun x : Counts × Bits => stamp x.1 t z :=
    (stamp_meas t z).comp measurable_fst
  exact ((remove_meas (z.1,true)).comp (field_meas.prodMk h)).prodMk h

lemma failSet_meas (α : unitInterval) (Δ : Time) (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) :
    MeasurableSet (failSet α Δ q y b g r t) := by
  simp only [failSet, ofPred_exists]
  refine MeasurableSet.iUnion fun p => ?_
  let Λ := Finset.Icc (-q : ℤ) q
  have e : {x : BoxRows q | isChange Λ y b g r t (fill x).1 (fill x).2 p ∧
      failRead α Δ Λ (oldCut y b (letters (fill x).2 p.1))
        (without (fill x).1 (fill x).2 t p.2.1)} =
      fill ⁻¹' ({x | isChange Λ y b g r t x.1 x.2 p} ∩
        ⋃ k : ℤ, {x | oldCut y b (letters x.2 p.1) = k} ∩
          {x | failRead α Δ Λ k (without x.1 x.2 t p.2.1)}) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun h => ⟨_,rfl,h⟩,fun ⟨k,h1,h2⟩ => h1 ▸ h2⟩
  rw [e]
  refine fill_meas ((isChange_set _ y b g r t p).inter (MeasurableSet.iUnion fun k => ?_))
  exact (measurable_snd (marks_set p fun U _ _ => oldCut y b U = k)).inter
    (without_meas t p.2.1 (failRead_set α Δ Λ k))

lemma changeTime_meas (q : ℕ) (y : ℤ) (b g : ℝ) (r t : Time) :
    Measurable (changeTime q y b g r t) := by
  intro C hC
  have e : changeTime q y b g r t ⁻¹' C =
      (⋃ p : Split, fill ⁻¹' ({x | isChange (Finset.Icc (-q : ℤ) q) y b g r t x.1 x.2 p} ∩
        {x | stamp x.1 t p.2.1 ∈ C})) ∪ ((changeSet q y b g r t)ᶜ ∩ {_x | (0:Time) ∈ C}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hx : x ∈ changeSet q y b g r t
    · obtain ⟨p,hp⟩ := hx
      rw [changeTime_eq hp]
      constructor
      · exact fun h => Or.inl ⟨p,hp,h⟩
      · rintro (⟨p',hp',h⟩|h)
        · rwa [hp.unique hp']
        · exact absurd ⟨p,hp⟩ h.1
    · have h0 : changeTime q y b g r t x = 0 := dite_eq_right hx
      rw [h0]
      constructor
      · exact fun h => Or.inr ⟨hx,h⟩
      · rintro (⟨p',hp',_⟩|h)
        · exact absurd ⟨p',hp'⟩ hx
        · exact h.2
  rw [e]
  exact (MeasurableSet.iUnion fun p => fill_meas ((isChange_set _ y b g r t p).inter
    (((stamp_meas t p.2.1).comp measurable_fst) hC))).union
      ((changeSet_meas q y b g r t).compl.inter (MeasurableSet.const _))

lemma changeTime_late {x : BoxRows q} (hx : x ∈ changeSet q y b g r t) :
    r < changeTime q y b g r t x ∧ changeTime q y b g r t x ≤ t := by
  obtain ⟨p,hp⟩ := hx
  rw [changeTime_eq hp]
  exact ⟨hp.2.2,arrival_horizon _ _ _ _⟩

end NearTie

end TetrominoDeposition.Mix
