/-
Le Chen. Pairing the stationary current with the current on the reflected fresh record. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
public import TetrominoDeposition.Ages.StationaryProfileInput
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private def reversed (X : Diagram Ω) : Diagram Ω :=
  { X with
    N := reflectCounts ∘ X.N
    B := reflectBits ∘ X.B
    clocks := reflect_inputs X.clocks }

private lemma mirror_law (X : Diagram Ω) (ν : Measure (Profile ℝ)) (t : ℝ) :
    IdentDistrib (fun z : Profile ℝ × Ω =>
      (reversed X).evolve t z.1 z.2 0 - z.1 0 - t*X.speed 0)
      (X.current t 0) (ν.prod X.law) (ν.prod X.law) := by
  have hr := (spatial_record_law X.clocks).comp
    (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
  have hd : IdentDistrib
      (Prod.map (id : Profile ℝ → Profile ℝ) (fun ω =>
        (reflectCounts (X.N ω),marks (reflectBits (X.B ω)))))
      (Prod.map id (fun ω => (X.N ω,marks (X.B ω))))
      (ν.prod X.law) (ν.prod X.law) := by
    refine ⟨hid.prodMap hr.aemeasurable_fst,hid.prodMap hr.aemeasurable_snd,?_⟩
    simp only [comp_def] at hr
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_snd,hr.map_eq]
  have hm : Measurable (fun z => X.profileFlow t 0 z - z.1 0 - t*X.speed 0) :=
    ((X.profileFlow_measurable t 0).sub measurable_fst.eval).sub measurable_const
  exact hd.comp hm

private lemma mirror_score {ω : Ω} {t q : ℝ} {x : ℤ} (hp : X.HasScore 0 t 0 x 0 ω q) :
    (reversed X).HasScore 0 t 0 (-x) 0 ω q := by
  obtain ⟨k,hk,rfl⟩ := hp
  refine ⟨k,?_,?_⟩
  · change passage (reflectCounts (X.N ω)) (marks (reflectBits (X.B ω)))
      (X.slab 0 t).val.1 (X.slab 0 t).val.2 (-x) 0 = ↑k
    rw [reflect_passage,neg_neg,neg_zero]
    exact hk
  · simp only [zero_mul,add_zero]
    rfl

lemma mirror (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) (n : ℕ) :
    ∃ J : Profile ℝ × Ω → ℝ, Integrable J (ν.prod X.law) ∧
      (∫ z, J z ∂(ν.prod X.law)) = 0 ∧
      (∀ u : ℝ, (ν.prod X.law).real {z | J z < u} = (ν.prod X.law).real {z | Y.gain n z < u}) ∧
      ∀ᵐ ω ∂X.law, ∀ P : Profile ℝ, P 0 = 0 → ∀ x : ℤ, ∀ q,
        X.HasScore 0 (Y.time n) 0 x 0 ω q →
        P (-x) + (q - Y.time n * X.speed 0) ≤ J (P,ω) := by
  have hd := mirror_law X ν (Y.time n)
  obtain ⟨hi,hm⟩ := (G.inv.2 (Y.time n) (zero_le_one.trans (Y.one n))).2 0
  refine ⟨_,hd.integrable_iff.mpr hi,hd.integral_eq.trans hm,fun u => ?_,?_⟩
  · exact congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_Iio (a:=u)))
  · filter_upwards [search_event (reversed X).clocks.1] with ω hω
    intro P hP x q hq
    have hh := (evolve_output G.line hω.1 hω.2 (Y.time n) P 0).1 _ _ (mirror_score hq)
    rw [hP,sub_zero,← add_sub_assoc]
    exact sub_le_sub hh le_rfl

end GapRow

end TetrominoDeposition.Ages.Diagram
