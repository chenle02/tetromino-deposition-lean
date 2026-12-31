/-
Le Chen. L:mix-cost: the bounds of all windows, the shift of the ages and
the records of the clocks give E:mix-53. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.Costs.Windows
import TetrominoDeposition.Mix.Costs.FewProb
import TetrominoDeposition.Mix.Costs.FewUpper
import TetrominoDeposition.Mix.Costs.Steep
import TetrominoDeposition.Mix.Costs.Records
import TetrominoDeposition.Mix.Costs.Shift
import TetrominoDeposition.Mix.PathCost.Dual

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)

lemma scale_same {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {X : Diagram S}
    {Y : Diagram S'} (h : Y.α = X.α) {t₀ : ℝ} {A : ℝ → ℝ} (hA : ScaleFrom X t₀ A) :
    ScaleFrom Y t₀ A := by
  intro s hs
  have := hA s hs
  unfold IsScale at this ⊢
  rwa [Diagram.speed_same Y X h]

/-- **L:mix-cost**, E:mix-53. -/
theorem costSupply : CostSupply.{v} := by
  intro HS HP HD HJ HT HB
  obtain ⟨Z, hZ, windows⟩ := windows_prob.{v}
  have HV := (PathCost.uniformDualCost HS HP).1
  have hbox := fun {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 4) =>
    box_prob HS HP HJ HB (fewUpper HS HP HJ) (fewLower HS HP HD HJ) (steepBound HS HP HJ HT)
      hε hε1
  obtain ⟨_, _, s₀, -, -, hs₀, scale⟩ := HS
  obtain ⟨_, _, _, t₁, -, -, -, -, ht₁, ratio⟩ := HP
  obtain ⟨_, _, _, _, t₂, -, -, -, -, ht₂, dual⟩ := HV
  let t₀ := max s₀ (max t₁ t₂)
  have ht : 1 ≤ t₀ := hs₀.trans (le_max_left _ _)
  have k₀ : s₀ ≤ t₀ := le_max_left _ _
  have k₁ : t₁ ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have k₂ : t₂ ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨t₀, ht, fun ε hε hε1 => ?_⟩
  obtain ⟨p, r₀, hp, -, box⟩ := hbox hε hε1
  refine ⟨p, max r₀ t₀, hp, le_max_right _ _, fun rs hrs => ?_⟩
  have hr : t₀ ≤ rs := (le_max_right _ _).trans hrs
  obtain ⟨C, hC, box⟩ := box rs t₀ ((le_max_left _ _).trans hrs) ht hr
  have h5 : (1:ℝ) ≤ 5 ^ p := one_le_pow₀ (by norm_num)
  have hK : 1 ≤ Z * C * 5 ^ p :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hZ hC) h5
  refine ⟨Z * C * 5 ^ p, hK, fun S _ X => ⟨?_, fun A hA => ?_⟩⟩
  · choose A hA using fun s : {s : ℝ // t₀ ≤ s} => (scale S X s (k₀.trans s.2)).1.exists
    refine ⟨fun s => if h : t₀ ≤ s then A ⟨s, h⟩ else 1, fun s hs => ?_⟩
    simp only [hs, dite_eq_left]
    exact hA ⟨s, hs⟩
  · obtain ⟨⟨-, -, hlam, -⟩, hbdd, -⟩ := dual S X rs (A rs) (k₂.trans hr) (hA rs hr)
    refine ⟨hbdd, hlam, fun lam hl e T u z he hT hu => ?_⟩
    refine costs_records X A t₀ _ lam ε _ p u z (by linarith) (by positivity) fun Y hY => ?_
    refine costs_shift Y A t₀ _ lam ε _ p u z he (by linarith : 0 ≤ T) (by linarith) fun W hW => ?_
    have hα := hW.trans hY
    have hA' := scale_same hα hA
    refine windows _ W A t₀ _ lam ε C p ht hA' (fun a b ha hab => ?_) hC ?_ (e + T) T u z hT
      (by linarith) hu
    · exact (ratio _ W a b (A a) (A b) (k₁.trans ha) hab (hA' a ha) (hA' b (ha.trans hab))).2.2
    · refine box _ W A lam hA' (fun a ha => ((scale _ W a (k₀.trans ha)).2 _ (hA' a ha)).2) ?_
      rw [Diagram.speed_same W X hα]
      exact hl

end TetrominoDeposition.Mix.Costs
