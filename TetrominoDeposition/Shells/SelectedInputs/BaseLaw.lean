/-
Le Chen. The canonical panel in law. On (-t,0) the reader of the stored pair is the flat
score field of the second sample, for all output sites at once. Hence its law at one site and
its oscillation. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.Canonical
public import TetrominoDeposition.Cell.SpatialOscillationSplit
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.SelectedInputs

open Cell (AxisZ)
open Graphical (Counts good Time)
open Selected (Greatest)

variable {X : AxisZ} {i : ℤ} {x : ℝ}

/-- The reader on the panel (-t,0). -/
def baseReader (t : ℝ) (i : ℤ) : AxisZ → ℝ := reader (before (-t)) (before (-t + t)) i

lemma base_meas (t : ℝ) (i : ℤ) : Measurable (baseReader t i) := reader_meas _ _ i

lemma base_eq {t : ℝ} (hX : RegularAxis X) (h : Greatest (Diameter.panel (-t) t X) i x) :
    baseReader t i X = x := reader_eq hX h

/-- The window of the oscillation estimate, read from the stored pair. -/
def baseOsc (t : ℝ) (m : ℕ) (i : ℤ) (X : AxisZ) : ℝ :=
  Gaussian.oscillation m i fun j => baseReader t j X

lemma baseOsc_meas (t : ℝ) (m : ℕ) (i : ℤ) : Measurable (baseOsc t m i) := by
  have e : baseOsc t m i = (Gaussian.radius m).sup'
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      (fun j X => |baseReader t (i+j) X - baseReader t i X|) := by
    funext X
    simp only [baseOsc, Gaussian.oscillation]
    exact (Finset.sup'_apply (C := fun _ : AxisZ => ℝ) _
      (fun j X => |baseReader t (i+j) X - baseReader t i X|) X).symm
  rw [e]
  exact Finset.measurable_sup' _ fun j _ =>
    (continuous_abs.measurable.comp ((base_meas t (i+j)).sub (base_meas t i)) :
      Measurable fun X => |baseReader t (i+j) X - baseReader t i X|)

lemma baseOsc_bound (t : ℝ) {m : ℕ} {i j : ℤ} (hj : j ∈ siteWindow i m) (X : AxisZ) :
    |baseReader t j X - baseReader t i X| ≤ baseOsc t m i X := by
  have h : |(j:ℝ) - i| ≤ m := hj
  rw [abs_le] at h
  have h1 : ((i - m : ℤ) : ℝ) ≤ j := by push_cast; linarith [h.1]
  have h2 : (j:ℝ) ≤ ((i + m : ℤ) : ℝ) := by push_cast; linarith [h.2]
  exact Cell.SpatialOscillation.inside (fun j => baseReader t j X)
    (Int.cast_le.mp h1) (Int.cast_le.mp h2)

universe u

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- Almost surely, for all sites at once. -/
lemma base_ae (A : PassageAgreement) (hm : MarkedClocks α P N B)
    (hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) w))
    (t : Time) :
    ∀ᵐ w ∂P.prod P, ∀ i : ℤ,
      Greatest (Diameter.panel (-(t:ℝ)) t (Prod.map (Cell.stored N B) (Cell.stored N B) w)) i
        (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t w.2) ∧
      baseReader t i (Prod.map (Cell.stored N B) (Cell.stored N B) w) =
        Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t w.2 := by
  have hg : ∀ᵐ w ∂P.prod P, good (N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae
      ((Cell.search_event hm.1).mono fun _ h => h.1)
  filter_upwards [hr, hg] with w hw hgood i
  have h := canonical_greatest A hgood (B w.2) (Cell.stored N B w.1) t i
  exact ⟨h, base_eq hw h⟩

lemma snd_law : (P.prod P).map Prod.snd = P := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The law at one site. -/
lemma base_law (A : PassageAgreement) (hm : MarkedClocks α P N B)
    (hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) w))
    (t : Time) (i : ℤ) :
    IdentDistrib (baseReader t i) (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 t)
      ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) P := by
  have hs : Measurable (Cell.stored N B) := Cell.stored_meas hm
  have hf : Measurable (Prod.map (Cell.stored N B) (Cell.stored N B)) := hs.prodMap hs
  have h4 := Cell.same_score (Cell.cell_inputs hm) .output 0 t i
  have hsc : AEMeasurable (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t) P :=
    h4.aemeasurable_fst
  have hsc' : AEMeasurable (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t)
      ((P.prod P).map Prod.snd) := by rw [snd_law]; exact hsc
  have h1 : IdentDistrib (baseReader t i)
      (baseReader t i ∘ Prod.map (Cell.stored N B) (Cell.stored N B))
      ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) (P.prod P) :=
    ⟨(base_meas t i).aemeasurable, ((base_meas t i).comp hf).aemeasurable,
      Measure.map_map (base_meas t i) hf⟩
  have h2 : IdentDistrib (baseReader t i ∘ Prod.map (Cell.stored N B) (Cell.stored N B))
      (fun w : Ω × Ω => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t w.2)
      (P.prod P) (P.prod P) :=
    IdentDistrib.of_ae_eq ((base_meas t i).comp hf).aemeasurable
      ((base_ae A hm hr t).mono fun w h => (h i).2)
  have h3 : IdentDistrib
      (fun w : Ω × Ω => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t w.2)
      (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t) (P.prod P) P :=
    ⟨hsc'.comp_measurable measurable_snd, hsc, by
      have e := AEMeasurable.map_map_of_aemeasurable hsc' measurable_snd.aemeasurable
      rw [snd_law] at e
      exact e.symm⟩
  exact ((h1.trans h2).trans h3).trans h4

/-- The oscillation at q = 1, from the same estimate for the flat score. -/
lemma base_osc (A : PassageAgreement) (hm : MarkedClocks α P N B)
    (hr : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) w))
    (t : Time) {C : ℝ} {m : ℕ} (i : ℤ)
    (h : Endgame.Moment P (fun ω => Gaussian.oscillation m i
      fun j => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 j t ω) 1 C (Real.sqrt m)) :
    Integrable (baseOsc t m i)
        ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) ∧
      ∫ X, baseOsc t m i X ∂(P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B)) ≤
        C * Real.sqrt m := by
  have hs : Measurable (Cell.stored N B) := Cell.stored_meas hm
  have hf : Measurable (Prod.map (Cell.stored N B) (Cell.stored N B)) := hs.prodMap hs
  set O : Ω → ℝ := fun ω => Gaussian.oscillation m i
    fun j => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 j t ω with hO
  obtain ⟨hOm, hOi, hOb⟩ := h
  have habs : (fun ω => |O ω| ^ (1:ℝ)) = O := by
    funext ω
    rw [Real.rpow_one, abs_of_nonneg (Cell.SpatialOscillation.osc_pos m i _)]
  rw [habs] at hOi hOb
  rw [Real.rpow_one] at hOb
  have hO' : Integrable O ((P.prod P).map Prod.snd) := by rw [snd_law]; exact hOi
  have hOs : Integrable (O ∘ Prod.snd) (P.prod P) :=
    (integrable_map_measure hO'.aestronglyMeasurable measurable_snd.aemeasurable).mp hO'
  have hae : baseOsc t m i ∘ Prod.map (Cell.stored N B) (Cell.stored N B) =ᵐ[P.prod P]
      O ∘ Prod.snd := by
    filter_upwards [base_ae A hm hr t] with w hw
    have e : (fun j => baseReader t j (Prod.map (Cell.stored N B) (Cell.stored N B) w)) =
        fun j => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 j t w.2 :=
      funext fun j => (hw j).2
    simp only [Function.comp_apply, baseOsc, e, hO]
  have hZ := (baseOsc_meas (t:ℝ) m i).aestronglyMeasurable
    (μ := (P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B)))
  refine ⟨(integrable_map_measure hZ hf.aemeasurable).mpr (hOs.congr hae.symm), ?_⟩
  rw [integral_map hf.aemeasurable hZ]
  have e1 : ∫ w, baseOsc t m i (Prod.map (Cell.stored N B) (Cell.stored N B) w) ∂P.prod P =
      ∫ w, (O ∘ Prod.snd) w ∂P.prod P := integral_congr_ae hae
  have e2 : ∫ w, (O ∘ Prod.snd) w ∂P.prod P = ∫ ω, O ω ∂(P.prod P).map Prod.snd :=
    (integral_map measurable_snd.aemeasurable hO'.aestronglyMeasurable).symm
  rw [e1, e2, snd_law]
  exact hOb

end TetrominoDeposition.Shells.SelectedInputs
