/-
Le Chen. Read the two lists after deleting the switch. Adapted from
Cell.IncrementPricesShort for the square score difference. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Brush
public import TetrominoDeposition.Cell.IncrementPricesDelete

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell
open Cell.Competition (SKey listed sletters tstamp tstamp_meas listed_set removeAt
  shiftKey tstamp_remove listed_remove sletters_shift shiftKey_tag)
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {b : Bits}
  {r s t Δ : Time} {y a i : ℤ} {q : ℕ} {x : ClockField} {Λ : Finset ℤ}

/-- The cut of the race over the launches U. -/
def cutOf (y a : ℤ) (U : List SKey) : ℤ := (contest y (a:ℝ) (sletters U)).cut

/-- At time s the launches of x split into U after s and V before s; the two
boundary sites satisfy E:fixed-necessary, and one of the sites k, k+1, k+2
has a launch in (s-Δ, s). -/
def splitTie (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (x : ClockField) (s : Time)
    (p : List SKey × List SKey) : Prop :=
  (listed x Λ t (p.1 ++ p.2) ∧ (∀ w ∈ p.1, s < tstamp x t w) ∧ ∀ w ∈ p.2, tstamp x t w < s) ∧
  brush y a (sletters p.1) (sletters p.2) ∧
  ∃ w ∈ p.2, (w.1.1 = cutOf y a p.1 ∨ w.1.1 = cutOf y a p.1 + 1 ∨ w.1.1 = cutOf y a p.1 + 2) ∧
    s - Δ < tstamp x t w

/-- E:fixed-necessary with D_r(Δ), at time s. -/
def waitTie (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (x : ClockField) (s : Time) : Prop :=
  ∃ p, splitTie Λ y a Δ t x s p

/-- The same, when a launch at i can be the deleted one. -/
def waitAt (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (i : ℤ) (x : ClockField) (s : Time) : Prop :=
  ∃ p, splitTie Λ y a Δ t x s p ∧ (i = cutOf y a p.1 ∨ i = cutOf y a p.1 + 1)

lemma splitTie.unique {p p' : List SKey × List SKey} (h : splitTie Λ y a Δ t x s p)
    (h' : splitTie Λ y a Δ t x s p') : p = p' := by
  have e := h.1.1.unique h'.1.1
  have f : ∀ {p}, splitTie Λ y a Δ t x s p →
      (p.1 ++ p.2).filter (fun w => decide (s < tstamp x t w)) = p.1 := by
    intro p h
    rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (h.1.2.1 w hw),
      List.filter_eq_nil_iff.2 fun w hw => by
        simpa using (h.1.2.2 w hw).le, List.append_nil]
  have e₁ : p.1 = p'.1 := by rw [← f h, ← f h', e]
  refine Prod.ext e₁ ?_
  rw [e₁] at e
  exact List.append_cancel_left e

/-! ### Measurability -/

lemma splitTie_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (p : List SKey × List SKey) :
    MeasurableSet {z : ClockField × Time | splitTie Λ y a Δ t z.1 z.2 p} := by
  have m : ∀ w, Measurable fun z : ClockField × Time => tstamp z.1 t w := fun w =>
    (tstamp_meas t w).comp measurable_fst
  have e : {z : ClockField × Time | splitTie Λ y a Δ t z.1 z.2 p} =
      (Prod.fst ⁻¹' {x | listed x Λ t (p.1 ++ p.2)} ∩
        ((⋂ w : {w // w ∈ p.1}, {z | z.2 < tstamp z.1 t w.1}) ∩
          ⋂ w : {w // w ∈ p.2}, {z | tstamp z.1 t w.1 < z.2})) ∩
      ({_z | brush y a (sletters p.1) (sletters p.2)} ∩
        ⋃ w : {w // w ∈ p.2}, {_z | w.1.1.1 = cutOf y a p.1 ∨ w.1.1.1 = cutOf y a p.1 + 1 ∨
          w.1.1.1 = cutOf y a p.1 + 2} ∩ {z | z.2 - Δ < tstamp z.1 t w.1}) := by
    ext z
    simp only [splitTie, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion,
      Subtype.forall, Subtype.exists, exists_prop]
  rw [e]
  refine ((measurable_fst (listed_set Λ t _)).inter ((MeasurableSet.iInter fun w => ?_).inter
    (MeasurableSet.iInter fun w => ?_))).inter ((MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun w => (MeasurableSet.const _).inter ?_))
  · exact measurableSet_lt measurable_snd (m w.1)
  · exact measurableSet_lt (m w.1) measurable_snd
  · exact measurableSet_lt (measurable_snd.sub_const Δ) (m w.1)

lemma waitTie_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) :
    MeasurableSet {z : ClockField × Time | waitTie Λ y a Δ t z.1 z.2} := by
  simp only [waitTie, ofPred_exists]
  exact MeasurableSet.iUnion fun p => splitTie_set Λ y a Δ t p

lemma waitAt_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (i : ℤ) :
    MeasurableSet {z : ClockField × Time | waitAt Λ y a Δ t i z.1 z.2} := by
  simp only [waitAt, ofPred_exists]
  exact MeasurableSet.iUnion fun p => (splitTie_set Λ y a Δ t p).inter (MeasurableSet.const _)

/-! ### At most two sites -/

lemma waitAt_two (x : ClockField) (s : Time) (I : Finset ℤ) :
    ∑ i ∈ I, (if waitAt Λ y a Δ t i x s then (1:ℝ≥0∞) else 0) ≤
      2 * if waitTie Λ y a Δ t x s then 1 else 0 := by
  by_cases h : waitTie Λ y a Δ t x s
  · obtain ⟨p,hp⟩ := h
    have hs : ∀ i, waitAt Λ y a Δ t i x s → i ∈ ({cutOf y a p.1,cutOf y a p.1 + 1} : Finset ℤ) := by
      rintro i ⟨p',hp',hi⟩
      rw [← hp.unique hp'] at hi
      simpa using hi
    have hT : waitTie Λ y a Δ t x s := ⟨p,hp⟩
    rw [ite_eq_left hT, mul_one, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_one]
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t:={cutOf y a p.1,cutOf y a p.1 + 1})
      fun i hi => hs i (Finset.mem_filter.1 hi).2)) ?_
    exact_mod_cast Finset.card_le_two
  · have : ∀ i ∈ I, (if waitAt Λ y a Δ t i x s then (1:ℝ≥0∞) else 0) = 0 := fun i _ =>
      ite_eq_right fun ⟨p,hp,_⟩ => h ⟨p,hp⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact bot_le

/-! ### Deleting the turning launch -/

/-- Deleting the launch w₀ at time u from a list gives a split at u. -/
lemma deleted_split {U V : List SKey} {w₀ : SKey} {u : Time} (hu : tstamp x t w₀ = u)
    (h₀ : ∀ v, u ≤ v ↔ w₀.2 < x w₀.1 v) (hl : listed x Λ t (U ++ w₀::V))
    (hnear : brush y a (sletters U) (sletters V))
    (hs : ∃ w ∈ V, (w.1.1 = cutOf y a U ∨ w.1.1 = cutOf y a U + 1 ∨ w.1.1 = cutOf y a U + 2) ∧
      u - Δ < tstamp x t w) :
    splitTie Λ y a Δ t (removeAt w₀.1 u x) u (U.map (shiftKey w₀),V.map (shiftKey w₀)) := by
  have hpw := List.pairwise_append.1 hl.2
  have hpV := List.pairwise_cons.1 hpw.2.1
  have hUs : ∀ w ∈ U, u < tstamp x t w := fun w hw => hu ▸ hpw.2.2 w hw _ List.mem_cons_self
  have hVs : ∀ w ∈ V, tstamp x t w < u := fun w hw => hu ▸ hpV.1 w hw
  have keep : ∀ w, tstamp x t w ≠ u →
      tstamp (removeAt w₀.1 u x) t (shiftKey w₀ w) = tstamp x t w := fun w hw =>
    tstamp_remove h₀ fun e => hw (by rw [e, hu])
  have ecut : cutOf y a (U.map (shiftKey w₀)) = cutOf y a U := by
    rw [cutOf, cutOf, sletters_shift]
  refine ⟨⟨listed_remove h₀ hl,?_,?_⟩,?_,?_⟩
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hUs w hw).ne']
    exact hUs w hw
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hVs w hw).ne]
    exact hVs w hw
  · rw [sletters_shift, sletters_shift]; exact hnear
  · obtain ⟨w,hw,h₁,h₂⟩ := hs
    refine ⟨shiftKey w₀ w,List.mem_map.2 ⟨w,hw,rfl⟩,?_,?_⟩
    · rw [shiftKey_tag, ecut]; exact h₁
    · rw [keep w (hVs w hw).ne]; exact h₂

end TetrominoDeposition.Sh.Lower
