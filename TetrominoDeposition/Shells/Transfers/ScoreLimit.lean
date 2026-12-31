/-
Le Chen. Restore the closed score threshold, including its atoms. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.LimitScore
public import TetrominoDeposition.Shells.Interior.CompareInputs
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {v a b r x y : ℝ} {B : Set AxisZ}

lemma success_mono {w : ℝ} {X : AxisZ} {p : History} (h : w ≤ x)
    (hp : Success v a b r x y X p) : Success v a b r w y X p :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,h.trans hp.2.2.2.2⟩

private lemma square_limit (h : GridData P f μ) (hb : MeasurableSet B)
    {D : ℕ → Set AxisZ} (hd : ∀ n, MeasurableSet (D n))
    (ha : ∀ X, RegularAxis X → Antitone (fun n => X ∈ D n))
    (hl : ∀ X, RegularAxis X → (∀ n, X ∈ D n) → X ∈ B)
    (b : ℝ≥0∞) (hbound : ∀ n, b ≤ (μ (D n))^2) : b ≤ (μ B)^2 := by
  have := h.probability
  let E (n : ℕ) := Prod.map f f ⁻¹' (D n ×ˢ D n)
  have hp := h.pres.prod h.pres
  have he (n) : MeasurableSet (E n) := ((hd n).prod (hd n)).preimage hp.measurable
  have hr : ∀ᵐ ω ∂P.prod P, RegularAxis (f ω.1) ∧ RegularAxis (f ω.2) :=
    (Measure.quasiMeasurePreserving_fst.ae h.reg).and
      (Measure.quasiMeasurePreserving_snd.ae h.reg)
  have hm : ∀ᵐ ω ∂P.prod P, Antitone (fun n => ω ∈ E n) := by
    filter_upwards [hr] with ω hw i j hij hj
    exact ⟨ha _ hw.1 hij hj.1,ha _ hw.2 hij hj.2⟩
  calc
    b ≤ ⨅ n, (P.prod P) (E n) := by
      refine le_iInf fun n => ?_
      rw [hp.measure_preimage ((hd n).prod (hd n)).nullMeasurableSet,Measure.prod_prod,← sq]
      exact hbound n
    _ = (P.prod P) (⋂ n, E n) := (measure_iInter_of_ae_antitone (s := E) hm
      (fun n => (he n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩).symm
    _ ≤ (P.prod P) (Prod.map f f ⁻¹' (B ×ˢ B)) := by
      apply measure_mono_ae
      filter_upwards [hr] with ω hw hω
      exact ⟨hl _ hw.1 (fun n => (mem_iInter.mp hω n).1),hl _ hw.2 (fun n => (mem_iInter.mp hω n).2)⟩
    _ = (μ B)^2 := by
      rw [hp.measure_preimage (hb.prod hb).nullMeasurableSet,Measure.prod_prod,sq]

lemma score_limit (h : GridData P f μ) (hv : 0 ≤ v) (hx : 0 < x)
    (hb : Reads (fun X => ∃ p, Success v a b r x y X p) B)
    (b₀ : ℝ≥0∞)
    (hm : ∀ w : ℝ, 0 < w → w < x →
      ∃ D, Reads (fun X => ∃ p, Success v a b r w y X p) D ∧ b₀ ≤ (μ D)^2) :
    b₀ ≤ (μ B)^2 := by
  obtain ⟨u,hu,hi,ht⟩ := exists_seq_strictMono_tendsto' hx
  choose D hd hbound using fun n => hm (u n) (hi n).1 (hi n).2
  refine square_limit h hb.1 (D := D) (fun n => (hd n).1) ?_ ?_ b₀ hbound
  · intro X hX i j hij hj
    obtain ⟨p,hp⟩ := ((hd j).2 _ hX).mp hj
    exact ((hd i).2 _ hX).mpr ⟨p,success_mono (hu.monotone hij) hp⟩
  · intro X hX hD
    refine (hb.2 _ hX).mpr (success_closed hv hx hX ?_)
    intro z _ hz
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hz)).exists
    obtain ⟨p,hp⟩ := ((hd n).2 _ hX).mp (hD n)
    exact ⟨p,success_mono (le_of_lt hn) hp⟩

end TetrominoDeposition.Shells.Transfers
