/-
Le Chen. Marked clocks on the space of regular axes, read from the backward half. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Shells.HistoryJoin.Read
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.HistoryJoin
open Cell (AxisZ RecordZ storeField fieldOf stored)
open Graphical (Counts regular)

def readN (X : Clock) : Counts := count X.1.2
def readB (X : Clock) : Cell.Bits := flag X.1.2

/-- Lift a map with almost surely regular values to the space of regular axes. -/
lemma lift_clock {S : Type*} [MeasurableSpace S] {M : Measure S} [IsProbabilityMeasure M]
    {f : S → AxisZ} (mf : Measurable f) (hf : ∀ᵐ s ∂M, RegularAxis (f s)) :
    ∃ g : S → Clock, Measurable g ∧ ∀ᵐ s ∂M, (g s).1 = f s := by
  classical
  obtain ⟨E, hE, mE, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf)
  obtain ⟨s₀, h₀⟩ := hf.exists
  have good : ∀ s, s ∉ E → RegularAxis (f s) := fun s hs => by
    by_contra h
    exact hs (hE h)
  refine ⟨fun s => if hs : s ∈ E then ⟨f s₀, h₀⟩ else ⟨f s, good s hs⟩, ?_, ?_⟩
  · have h : ∀ s, RegularAxis (if s ∈ E then f s₀ else f s) := fun s => by
      by_cases hs : s ∈ E
      · simpa [hs] using h₀
      · simpa [hs] using good s hs
    have e : (fun s => if hs : s ∈ E then (⟨f s₀, h₀⟩ : Clock) else ⟨f s, good s hs⟩) =
        fun s => ⟨if s ∈ E then f s₀ else f s, h s⟩ := by
      funext s
      by_cases hs : s ∈ E <;> simp [hs]
    rw [e]
    exact (Measurable.ite mE measurable_const mf).subtype_mk
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
    simp [hs]

theorem readsSupply : ReadsSupply := by
  intro α _
  obtain ⟨Ω, _, P, hP, N, B, hc⟩ := Cell.bits_exist.{0} α
  have hs := Cell.stored_meas hc
  have hQ : IsProbabilityMeasure (P.map (stored N B)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have mf : Measurable (Prod.map (stored N B) (stored N B)) := hs.prodMap hs
  have hn := Graphical.regular_ae hc.1
  have hu := unbounded hc.1
  have hf : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map (stored N B) (stored N B) w) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hn] with w h1 h2
    exact ⟨_, _, _, _, h1, h2, rfl⟩
  obtain ⟨g, mg, hg⟩ := lift_clock mf hf
  have mv : Measurable (Subtype.val : Clock → AxisZ) := measurable_subtypeVal
  have hμ : IsProbabilityMeasure ((P.prod P).map g) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  have law : ((P.prod P).map g).map Subtype.val =
      (P.map (stored N B)).prod (P.map (stored N B)) := by
    rw [Measure.map_map mv mg, Measure.map_prod_map P P hs hs]
    exact Measure.map_congr hg
  have back : MeasurePreserving (fun X : Clock => X.1.2) ((P.prod P).map g)
      (P.map (stored N B)) := by
    have h1 : MeasurePreserving (Subtype.val : Clock → AxisZ) ((P.prod P).map g)
      ((P.map (stored N B)).prod (P.map (stored N B))) := ⟨mv, law⟩
    exact measurePreserving_snd.comp h1
  let U : Set Clock := {X | ∀ i : ℤ, ∀ k : ℕ, ∃ t : ℕ, k < readN X i t}
  have mr : Measurable (fun X : Clock => X.1.2) := measurable_snd.comp mv
  have mN : Measurable readN := count_meas.comp mr
  have mB : Measurable readB := flag_meas.comp mr
  have mU : MeasurableSet U := by
    have e : U = ⋂ i : ℤ, ⋂ k : ℕ, ⋃ t : ℕ, {X | k < readN X i t} := by
      ext X; simp [U]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun t =>
      measurableSet_lt measurable_const ((count_at i t).comp mr)
  have hU : ∀ᵐ X ∂(P.prod P).map g, X ∈ U := by
    refine (ae_map_iff mg.aemeasurable mU).2 ?_
    filter_upwards [hg, Measure.quasiMeasurePreserving_snd.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hu] with w h1 h2 h3 i k
    obtain ⟨t, ht⟩ := h3 i k
    refine ⟨⌈t⌉₊, ht.trans_le ?_⟩
    have e : readN (g w) = N w.2 := by
      rw [readN, h1]; exact count_store h2 (B w.2)
    rw [e]
    exact (h2 i).2.1 (Nat.le_ceil t)
  have half : ∀ X ∈ U, X.1.2 = stored readN readB X := by
    intro X hX
    obtain ⟨n, m, b, c, -, hm, e⟩ := X.2
    have e' : X.1.2 = storeField (fieldOf m c) := congrArg Prod.snd e
    have h1 : readN X = m := by rw [readN, e']; exact count_store hm c
    have h2 : readB X = c := by
      rw [readB, e']
      exact flag_store hm (fun i k => (hX i k).elim fun t ht => ⟨t, h1 ▸ ht⟩) c
    change X.1.2 = storeField (fieldOf (readN X) (readB X))
    rw [h1, h2, e']
  have same : (fun ω => (count (stored N B ω), flag (stored N B ω))) =ᵐ[P]
      fun ω => (N ω, B ω) := by
    filter_upwards [hn, hu] with ω h1 h2
    exact Prod.ext (count_store h1 (B ω)) (flag_store h1 h2 (B ω))
  have hpair : Measurable (fun x : RecordZ => (count x, flag x)) := count_meas.prodMk flag_meas
  have ident : IdentDistrib (stored N B) (fun X : Clock => X.1.2) P ((P.prod P).map g) :=
    ⟨hs.aemeasurable, mr.aemeasurable, back.map_eq.symm⟩
  refine ⟨(P.prod P).map g, hμ, readN, readB, ?_, ?_, hU.mono half⟩
  · refine marked_law hc mN mB (ae_of_all _ fun X i => ?_)
      ((IdentDistrib.of_ae_eq (hpair.comp hs).aemeasurable same).symm.trans (ident.comp hpair))
    obtain ⟨n, m, b, c, -, hm, e⟩ := X.2
    have e' : readN X = m := by rw [readN, e]; exact count_store hm c
    rw [e']
    exact ⟨(hm i).1, (hm i).2.1, (hm i).2.2.1⟩
  · have h : ((P.prod P).map g).map (stored readN readB) = P.map (stored N B) :=
      (Measure.map_congr (hU.mono fun X hX => (half X hX).symm)).trans back.map_eq
    rw [law, h]

end TetrominoDeposition.Exchange.Radii
