/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): the marked record restarted at a
deterministic time t is again a marked line record with the same sticky fraction. Book,
Chapter 17; the law of the future is `Cell.markedRestart` (Chapters 2 and 4).
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

namespace ArcGain

section Transfer

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {P : Measure Ω} {P' : Measure Ω'} {Y : Ω → E} {Y' : Ω' → E}

/-- Independence of measurable functions of a vector depends only on its law. -/
lemma iIndepFun_of_identDistrib {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (h : IdentDistrib Y Y' P P') {f : ∀ i, E → β i} (hf : ∀ i, Measurable (f i))
    (hi : iIndepFun (fun i ω => f i (Y' ω)) P') : iIndepFun (fun i ω => f i (Y ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hs
  have hpre (i : ι) (hi : i ∈ S) : MeasurableSet (f i ⁻¹' sets i) := hf i (hs i hi)
  have hinter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S hpre
  have e₁ : (⋂ i ∈ S, (fun ω => f i (Y ω)) ⁻¹' sets i) = Y ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  have e₂ : (⋂ i ∈ S, (fun ω => f i (Y' ω)) ⁻¹' sets i) =
      Y' ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  rw [e₁, h.measure_mem_eq hinter, ← e₂, hi S hs]
  refine Finset.prod_congr rfl fun i hi => ?_
  exact (h.measure_mem_eq (hpre i hi)).symm

/-- Independence of two measurable functions of a vector depends only on its law. -/
lemma indepFun_of_identDistrib {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (h : IdentDistrib Y Y' P P') {f : E → β} {g : E → γ} (hf : Measurable f)
    (hg : Measurable g) (hi : IndepFun (fun ω => f (Y' ω)) (fun ω => g (Y' ω)) P') :
    IndepFun (fun ω => f (Y ω)) (fun ω => g (Y ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro s t hs ht
  have e : (fun ω => f (Y ω)) ⁻¹' s ∩ (fun ω => g (Y ω)) ⁻¹' t = Y ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) :=
    rfl
  have e' : (fun ω => f (Y' ω)) ⁻¹' s ∩ (fun ω => g (Y' ω)) ⁻¹' t =
      Y' ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [e, h.measure_mem_eq ((hf hs).inter (hg ht)), ← e', hi s t hs ht]
  exact congrArg₂ _ (h.measure_mem_eq (hf hs)).symm (h.measure_mem_eq (hg ht)).symm

/-- A law of a measurable function of a vector depends only on the law of the vector. -/
lemma hasLaw_of_identDistrib {β : Type*} [MeasurableSpace β] {μ : Measure β}
    (h : IdentDistrib Y Y' P P') {f : E → β} (hf : Measurable f)
    (hl : HasLaw (fun ω => f (Y' ω)) μ P') : HasLaw (fun ω => f (Y ω)) μ P :=
  ⟨(h.comp hf).aemeasurable_fst, (h.comp hf).map_eq.trans hl.map_eq⟩

end Transfer

section Paths

lemma shiftCounts_mono {n : Counts} {i : ℤ} (hn : Monotone (n i)) (t : Time) :
    Monotone (shiftCounts t n i) :=
  fun _ _ h => Nat.sub_le_sub_right (hn (add_le_add_right h t)) _

lemma shiftCounts_cadlag {n : Counts} {i : ℤ} (hn : Monotone (n i)) (hc : IsCadlag (n i))
    (t : Time) : IsCadlag (shiftCounts t n i) := by
  suffices h : IsCadlag (fun s => n i (t + s)) from
    h.continuous_comp (g := fun k => k - n i t) continuous_of_discreteTopology
  have ha : Continuous (fun r : Time => t + r) := by fun_prop
  exact ⟨fun s => (hc.isRightContinuous (t + s)).comp
        (f := fun r => t + r) ha.continuousWithinAt (fun _ hr => add_lt_add_right hr t),
    fun s => ⟨_, (hn.tendsto_leftLim (t + s)).comp (Cell.add_tends_left t s)⟩⟩

end Paths

/-- The pair of the restarted counts and bits as a function of the restarted
catalogue of `Cell.resumeAt`, read back from marks to bits. -/
def unmark (z : Counts × Marks) : Counts × Cell.Bits := (z.1, fun p => (z.2 p).2)

lemma unmark_meas : Measurable unmark :=
  measurable_fst.prodMk (Measurable.of_eval fun p =>
    measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd))

lemma unmark_resume (t : Time) (n : Counts) (k : Cell.Bits) :
    unmark (Cell.resumeAt t (n, Cell.marks k)) = (shiftCounts t n, shiftBits t n k) := rfl

lemma unmark_marks (n : Counts) (k : Cell.Bits) : unmark (n, Cell.marks k) = (n, k) := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- The restarted counts and bits have the joint law of the record. -/
lemma restart_identDistrib (hm : MarkedClocks α P N K) (t : Time) :
    IdentDistrib (fun ω => (shiftCounts t (N ω), shiftBits t (N ω) (K ω)))
      (fun ω => (N ω, K ω)) P P := by
  have hI := Cell.cell_inputs hm
  have hR := ((Cell.markedRestart.2 (Cell.cellLaw α) Ω P N (Cell.marks ∘ K) hI t).2.comp
    measurable_fst).comp unmark_meas
  exact hR

/-- The record restarted at a deterministic time t is a marked line record
with the same sticky fraction α. -/
theorem restart_marked (hm : MarkedClocks α P N K) (t : Time) :
    MarkedClocks α P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω)) := by
  have hd := restart_identDistrib hm t
  obtain ⟨⟨hN, hpath, hlines, hinc, hlaw⟩, hK, hNK, hbits, hbern⟩ := hm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (Cell.elapsed_meas t).comp hN
  · filter_upwards [hpath] with ω hω i
    exact ⟨by simp [shiftCounts], shiftCounts_mono (hω i).2.1 t,
      shiftCounts_cadlag (hω i).2.1 (hω i).2.2 t⟩
  · exact iIndepFun_of_identDistrib hd (f := fun i (y : Counts × Cell.Bits) => y.1 i)
      (fun i => (measurable_pi_apply i).comp measurable_fst) hlines
  · intro i n s hs
    exact iIndepFun_of_identDistrib hd
      (f := fun (j : Fin n) (y : Counts × Cell.Bits) => y.1 i (s j.succ) - y.1 i (s j.castSucc))
      (fun j => by fun_prop) (hinc i n s hs)
  · intro i s u hsu
    exact hasLaw_of_identDistrib hd (f := fun y : Counts × Cell.Bits => y.1 i u - y.1 i s)
      (by fun_prop) (hlaw i s u hsu)
  · exact measurable_snd.comp ((unmark_meas.comp (Cell.resume_meas t)).comp
      (hN.prodMk (Cell.marks_meas.comp hK)))
  · exact indepFun_of_identDistrib hd measurable_fst measurable_snd hNK
  · exact iIndepFun_of_identDistrib hd (f := fun j (y : Counts × Cell.Bits) => y.2 j)
      (fun j => (measurable_pi_apply j).comp measurable_snd) hbits
  · intro j
    exact hasLaw_of_identDistrib hd (f := fun y : Counts × Cell.Bits => y.2 j)
      ((measurable_pi_apply j).comp measurable_snd) (hbern j)

end ArcGain

end TetrominoDeposition.Ring
