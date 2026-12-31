/-
Le Chen. Meeting measurability assembled from R0 (rReal <= 0), R1 (positive ring-free
cut clock) and the named open R2 proposition (original ring at the cut clock time).
The other eleven Regular fields are unconditional given MarkedClocks and GoodSet.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.InsEventR0
public import TetrominoDeposition.Exchange.PriceTable.CappedLe
public import TetrominoDeposition.Exchange.PriceTable.SizesMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace MeetingR

/-- Ring event in the two jointly measurable readings. -/
lemma ring_read {n : Counts} (hn : regular n) (a : ℤ) (t : Time) :
    ring n a t ↔ 0 < t ∧ openCount (n a) t < CountingPath.path (n a) t := by
  rw [open_read (hn a).1 (hn a).2.1, right_read (hn a).2.1 (hn a).2.2.1]
  rfl

lemma ringRead_meas : MeasurableSet
    {p : (Time → ℕ) × Time | 0 < p.2 ∧ openCount p.1 p.2 < CountingPath.path p.1 p.2} := by
  exact (measurableSet_lt (measurable_const (a := (0 : Time))) measurable_snd).inter
    (measurableSet_lt open_meas right_meas)

section Domains

variable {Ω : Type*} [MeasurableSpace Ω]

def insR0Domain (horReal : ℝ) (good : Set Ω) : Set (Cut × Ω) :=
  {p | p.2 ∈ good ∧ horReal - p.1.1 ≤ 0}

def insR1Domain (hor : Time) (horReal : ℝ) (N : Ω → Counts) (good : Set Ω) : Set (Cut × Ω) :=
  {p | p.2 ∈ good ∧ 0 < horReal - p.1.1 ∧ Real.toNNReal (horReal - p.1.1) ≤ hor ∧
    ∀ a : ℤ, ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))}

def insR2Domain (hor : Time) (horReal : ℝ) (N : Ω → Counts) (good : Set Ω) : Set (Cut × Ω) :=
  {p | p.2 ∈ good} ∩ (insR0Domain horReal good ∪ insR1Domain hor horReal N good)ᶜ

/-- Named open R2 measurability proposition: insEvent on the bad domain of good clocks. -/
def MeetingR2Open (N : Ω → Counts) (B : Ω → Bits) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (good : Set Ω) : Prop :=
  MeasurableSet {p : Cut × Ω | p ∈ insR2Domain hor horReal N good ∧
    PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 p.1.2} ∧
  MeasurableSet {p : Cut × Ω | p ∈ insR2Domain hor horReal N good ∧
    PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (p.1.2 + 1)}

lemma insR0Domain_meas {good : Set Ω} (hS : MeasurableSet good) (horReal : ℝ) :
    MeasurableSet (insR0Domain horReal good) := by
  have h1 : MeasurableSet {p : Cut × Ω | p.2 ∈ good} := hS.preimage measurable_snd
  have h2 : MeasurableSet {p : Cut × Ω | horReal - p.1.1 ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have he : insR0Domain horReal good = {p : Cut × Ω | p.2 ∈ good} ∩
      {p : Cut × Ω | horReal - p.1.1 ≤ 0} := by
    ext p
    simp only [insR0Domain, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [he]
  exact h1.inter h2

lemma insR1Domain_meas {good : Set Ω} {N : Ω → Counts} (hS : MeasurableSet good)
    (hN : Measurable N) (hg : ∀ ω ∈ good, Graphical.good (N ω)) (hor : Time) (horReal : ℝ) :
    MeasurableSet (insR1Domain hor horReal N good) := by
  have hG : MeasurableSet {p : Cut × Ω | p.2 ∈ good} := hS.preimage measurable_snd
  have hrIns : Measurable (fun p : Cut × Ω => Real.toNNReal (horReal - p.1.1)) :=
    continuous_real_toNNReal.measurable.comp (by fun_prop)
  have h1 : MeasurableSet {p : Cut × Ω | 0 < horReal - p.1.1} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {p : Cut × Ω | Real.toNNReal (horReal - p.1.1) ≤ hor} :=
    measurableSet_le hrIns measurable_const
  have hNoR : ∀ a : ℤ, MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} := by
    intro a
    let q : Cut × Ω → (Time → ℕ) × Time := fun p =>
      (fun u : Time => N p.2 a u, Real.toNNReal (horReal - p.1.1))
    have hq1 : Measurable (fun p : Cut × Ω => fun u : Time => N p.2 a u) := by
      apply Measurable.of_eval
      intro u
      exact (measurable_pi_apply u).comp ((measurable_pi_apply a).comp (hN.comp measurable_snd))
    have hq : Measurable q := hq1.prodMk hrIns
    have hRa : MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
        Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} := by
      have he : {p : Cut × Ω | p.2 ∈ good ∧
          Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} =
          {p : Cut × Ω | p.2 ∈ good} ∩
          q ⁻¹' {s : (Time → ℕ) × Time | 0 < s.2 ∧ openCount s.1 s.2 < CountingPath.path s.1 s.2} := by
        ext p
        show (p.2 ∈ good ∧ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))) ↔
          (p.2 ∈ good ∧ (0 < Real.toNNReal (horReal - p.1.1) ∧
            openCount (fun u : Time => N p.2 a u) (Real.toNNReal (horReal - p.1.1)) <
              CountingPath.path (fun u : Time => N p.2 a u) (Real.toNNReal (horReal - p.1.1))))
        by_cases hp : p.2 ∈ good
        · exact and_congr_right fun _ => ring_read ((hg p.2 hp).1) a _
        · simp only [hp, false_and]
      rw [he]
      exact hG.inter (ringRead_meas.preimage hq)
    have heC : {p : Cut × Ω | p.2 ∈ good ∧
        ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} =
        {p : Cut × Ω | p.2 ∈ good} ∩ {p : Cut × Ω | p.2 ∈ good ∧
          Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [heC]
    exact hG.inter hRa.compl
  have hA3 : MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      ∀ a : ℤ, ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} := by
    have he : {p : Cut × Ω | p.2 ∈ good ∧
        ∀ a : ℤ, ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} =
        ⋂ a : ℤ, {p : Cut × Ω | p.2 ∈ good ∧
          ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro ⟨hp, hall⟩
        exact fun a => ⟨hp, hall a⟩
      · intro h
        exact ⟨(h 0).1, fun a => (h a).2⟩
    rw [he]
    exact MeasurableSet.iInter hNoR
  have hA12 : MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧ 0 < horReal - p.1.1 ∧
      Real.toNNReal (horReal - p.1.1) ≤ hor} := by
    have he : {p : Cut × Ω | p.2 ∈ good ∧ 0 < horReal - p.1.1 ∧
        Real.toNNReal (horReal - p.1.1) ≤ hor} =
        {p : Cut × Ω | p.2 ∈ good} ∩ {p : Cut × Ω | 0 < horReal - p.1.1} ∩
        {p : Cut × Ω | Real.toNNReal (horReal - p.1.1) ≤ hor} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [he]
    exact (hG.inter h1).inter h2
  have heD : insR1Domain hor horReal N good =
      {p : Cut × Ω | p.2 ∈ good ∧ 0 < horReal - p.1.1 ∧
        Real.toNNReal (horReal - p.1.1) ≤ hor} ∩
      {p : Cut × Ω | p.2 ∈ good ∧
        ∀ a : ℤ, ¬ Graphical.ring (N p.2) a (Real.toNNReal (horReal - p.1.1))} := by
    ext p
    simp only [insR1Domain, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [heD]
  exact hA12.inter hA3

lemma insR2Domain_meas {good : Set Ω} {N : Ω → Counts} (hS : MeasurableSet good)
    (hN : Measurable N) (hg : ∀ ω ∈ good, Graphical.good (N ω)) (hor : Time) (horReal : ℝ) :
    MeasurableSet (insR2Domain hor horReal N good) := by
  have hG : MeasurableSet {p : Cut × Ω | p.2 ∈ good} := hS.preimage measurable_snd
  have hU := (insR0Domain_meas hS horReal).union (insR1Domain_meas hS hN hg hor horReal)
  exact hG.inter hU.compl

lemma insEvent_zf_meas_R0 {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    {hor : Time} {horReal : ℝ} {l : Ordered.Offers} {good : Set Ω} {S : Set (Cut × Ω)}
    (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hgood : ∀ x ∈ S, Graphical.good (N x.2))
    (hr0 : ∀ x ∈ S, horReal - x.1.1 ≤ 0) (zf : (Cut × Ω) → ℤ) (hzf : Measurable zf) :
    MeasurableSet {p : Cut × Ω | p ∈ S ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} := by
  let Ncl : (Cut × Ω) → Counts := fun p => N p.2
  let Bcl : (Cut × Ω) → Bits := fun p => B p.2
  let ofn : (Cut × Ω) → Cut := fun p => p.1
  have hNcl : Measurable Ncl := hN.comp measurable_snd
  have hBcl : Measurable Bcl := hB.comp measurable_snd
  have hofn : Measurable ofn := measurable_fst
  have hSz (z : ℤ) : MeasurableSet (S ∩ {p : Cut × Ω | zf p = z}) := by
    have heq : {p : Cut × Ω | zf p = z} = zf ⁻¹' {z} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [heq]
    exact hS.inter (hzf (measurableSet_singleton z))
  have hpart (z : ℤ) : MeasurableSet {p : Cut × Ω | p ∈ (S ∩ {p | zf p = z}) ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 z} := by
    have h := InsR0.insEvent_meas_at_zero (Ncl := Ncl) (Bcl := Bcl) (ofn := ofn) (S := S ∩ {p | zf p = z})
      (hor := hor) (horReal := horReal) (l := l) hNcl hBcl hofn (hSz z)
      (fun x hx => hgood x hx.1) (fun x hx => hr0 x hx.1) z
    exact h
  have heq : {p : Cut × Ω | p ∈ S ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} =
      ⋃ z : ℤ, {p : Cut × Ω | p ∈ (S ∩ {p | zf p = z}) ∧
        PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 z} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hpS, hi⟩
      exact ⟨zf p, ⟨⟨hpS, rfl⟩, hi⟩⟩
    · rintro ⟨z, ⟨hpS, hzp⟩, hi⟩
      refine ⟨hpS, ?_⟩
      rw [hzp]
      exact hi
  rw [heq]
  exact MeasurableSet.iUnion hpart

end Domains

end MeetingR

end TetrominoDeposition.Exchange.PriceTable
