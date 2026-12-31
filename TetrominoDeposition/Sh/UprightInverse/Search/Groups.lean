/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Groups.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.SlabRead
public import TetrominoDeposition.Sh.UprightInverse.Search.Search
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell Cell.PhysicalScaleRatio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time} {S : Set Counts}

/-- Measurable proxy for success on a single slab starting at a. -/
def trial (N : Ω → Counts) (S : Set Counts) (a : Time) : Set Ω :=
  (elapsed a ∘ N) ⁻¹' S

omit [IsProbabilityMeasure P] in
lemma trial_meas (hc : Clocks P N) (h : MeasurableSet S) (a : Time) :
    MeasurableSet (trial N S a) :=
  h.preimage ((elapsed_meas a).comp hc.1)

lemma trial_stop (hc : Clocks P N) (h : LocalTest t S) {a e : Time} (he : a+t ≤ e) :
    RecProx P (preStopped N (fun _ => full) e) (trial N S a) := by
  refine ⟨(elapsed a ∘ Prod.fst) ⁻¹' S, h.1.preimage ((elapsed_meas a).comp measurable_fst),?_⟩
  filter_upwards [search_event hc] with ω hω
  exact (h.2 _ hω.1 a e he).symm

lemma trial_resume (hc : Clocks P N) (h : MeasurableSet S) {a e : Time} (he : e ≤ a) :
    RecProx P (preResume N (fun _ => full) e) (trial N S a) := by
  have hp : RecProx P (preResume N (fun _ => full) a) (trial N S a) :=
    ⟨Prod.fst ⁻¹' S,h.preimage measurable_fst,ae_of_all _ (fun _ => Iff.rfl)⟩
  obtain ⟨u,hu⟩ := exists_add_of_le he
  rw [hu] at hp
  rw [hu]
  exact RecProx.resume_shift (Sh.Anchor.full_marked hc) hp

def batch (N : Ω → Counts) (S : Set Counts) (t a : Time) (k : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range k, trial N S (gridTime a t j)

lemma batch_prob (hc : Clocks P N) (h : LocalTest t S) (a : Time) (k : ℕ) :
    P.real (batch N S t a k) = P.real (N ⁻¹' S) ^ k := by
  have hm := Sh.Anchor.full_marked hc
  have hd := uncolour_law (cell_inputs hm)
  have hprod := measureReal_prod_of_interval_prox hm
    (fun j => trial N S (gridTime a t j)) (gridTime a t) (fun j => gridTime a t (j+1))
    (fun _ _ hij => gridTime_le t.coe_nonneg hij)
    (fun j => trial_stop hc h le_rfl)
    (fun j c s hs => trial_resume hc h.1 (by rw [← hs]; exact le_self_add)) k
  unfold batch
  rw [hprod]
  have ht (u : Time) : P.real (trial N S u) = P.real (N ⁻¹' S) :=
    congrArg ENNReal.toReal ((hd u).2.measure_mem_eq h.1)
  simp only [ht, Finset.prod_const, Finset.card_range]

lemma batch_stop (hc : Clocks P N) (h : LocalTest t S) (a : Time) (k : ℕ) :
    RecProx P (preStopped N (fun _ => full) (gridTime a t k)) (batch N S t a k) := by
  unfold batch
  apply RecProx.of_finset
  intro j hj
  exact trial_stop hc h (gridTime_le t.coe_nonneg
    (show j+1 ≤ k from Finset.mem_range.mp hj))

lemma batch_resume (hc : Clocks P N) (h : MeasurableSet S) (a : Time) (k : ℕ) :
    RecProx P (preResume N (fun _ => full) a) (batch N S t a k) := by
  unfold batch
  apply RecProx.of_finset
  intro j _
  exact trial_resume hc h (gridTime_le t.coe_nonneg (Nat.zero_le j))

end TetrominoDeposition.Sh.Upright.Inverse.Search
