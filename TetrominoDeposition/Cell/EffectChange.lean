/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlideModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

include hc in
lemma RecordModel.change_two (hp : RecordModel P ρ J D Φ X) (t s : Time) :
    MemLp (replacementDiff D Φ t s) 2 (P.prod P) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hr := refresh_mp hc t s
  have he := hp.pull_pair hr (K:=renewPiece t s) (renew_tape t s)
  exact (hp.mem.comp_measurePreserving hf).sub ((memLp_congr_ae he).mpr
    ((Lp.memLp X).comp_measurePreserving (hr.comp (hp.law.prod hp.law))))

lemma RecordModel.test_change {Y : FilmL ρ} {Ψ : Catalogue → ℝ}
    (hp : RecordModel P ρ J D Φ X) (hq : RecordModel P ρ J D Ψ Y)
    (hy : keepOne hc t h l d Y = Y) :
    (∫ p : Ω × Ω, Ψ (D p.1)*replacementDiff D Φ (t+h) l p ∂P.prod P) =
      inner ℝ Y (oneEffect hc t h l d X) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hi : Integrable (fun p : Ω × Ω =>
      Ψ (D p.1)*replacementDiff D Φ (t+h) l p) (P.prod P) :=
    (hq.mem.comp_measurePreserving hf).integrable_mul (hp.change_two hc _ _)
  have hr := refresh_mp hc (t+h) l
  have he := hp.pull_pair hr (K:=renewPiece (t+h) l) (renew_tape (t+h) l)
  have hm := ((memLp_congr_ae he).mpr
    ((Lp.memLp X).comp_measurePreserving (hr.comp (hp.law.prod hp.law)))).integrable one_le_two
  rw [effect_test hc hy,← hq.pair hp,← hq.pair (hp.read_mean hc (t+h) l),
    integral_prod _ hi]
  unfold pairing
  refine Eq.trans ?_ (integral_sub (hq.mem.integrable_mul hp.mem)
    (hq.mem.integrable_mul (hp.read_mean hc (t+h) l).mem))
  apply integral_congr_ae
  filter_upwards [hm.prod_right_ae] with ω hw
  rw [integral_const_mul]
  simp only [replacementDiff]
  rw [integral_sub (integrable_const _) hw]
  simp [intervalReadMean,mul_sub]

end Chord

end TetrominoDeposition.Cell
