/-
Le Chen. The four original gains and the gain on the fresh interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalSamples

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row : ℕ → Ω → Offers.Row} {M : ℕ → Measure MiddleSample}
  {F : ℕ → Measure FreshSample}

/-- The site may move with the horizon, and the duration can be twice the horizon. -/
lemma gain_scale {ι : Type} {ω : ℕ → Measure (ι → ℝ)} {i : ι}
    (hl : LocalBounds P data ν) (s : ℕ → Time) (y : ℕ → ℤ) (hs : ∀ n, s n ≤ 2 * (n : Time))
    (h : ∀ᶠ n : ℕ in atTop, (ω n).map (fun x => x i) =
      (P.prod ν).map (data.gain (s n) (y n))) : AtScale ω i data.B := by
  refine at_scale (y := fun n => data.gain (s n) (y n)) h ?_
  intro q hq
  obtain ⟨C, hC, hc⟩ := hl.1 q hq
  exact ⟨C, hC, hc.mono fun n hn => hn (s n) (hs n) (y n)⟩

/-- Project the walk and gain together to the gain, keeping the duration n. -/
lemma fresh_gain {σ : Measure MiddleSample} {τ : Measure FreshSample} (r : ℕ)
    (h : τ.map (fun s => (s.2.1, s.2.2)) = σ.map (fun s => (s.2.1, s.2.2.1 0))) :
    (τ.map (readFresh r)).map (fun x => x .gain) =
      (σ.map (readMiddle r)).map (fun x => x .gainZero) := by
  have hm : Measurable (fun s : MiddleSample => (s.2.1, s.2.2.1 0)) :=
    measurable_snd.fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd.fst)
  have e := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd (measurable_snd.fst.prodMk measurable_snd.snd),
    Measure.map_map measurable_snd hm] at e
  rw [Measure.map_map (measurable_pi_apply _) (measurable_readFresh r),
    Measure.map_map (measurable_pi_apply _) (measurable_readMiddle r)]
  exact e

lemma gains (r : ℕ → ℕ) (hl : LocalBounds P data ν)
    (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν))
    (hf : ∀ᶠ n : ℕ in atTop, (F n).map (fun s => (s.2.1, s.2.2)) =
      (M n).map (fun s => (s.2.1, s.2.2.1 0))) :
    Gains (fun n => (M n).map (readMiddle (r n))) (fun n => (F n).map (readFresh (r n)))
      data.B := by
  have ht (n : ℕ) : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  have h (i : Middle) := hm.mono fun n hn =>
    coordinate_map hn (measurable_readMiddle (r n)) i
  refine ⟨gain_scale hl _ (fun _ => 0) ht (h .gainZero),
    gain_scale hl _ (fun n => r n) ht (h .gainPlus),
    gain_scale hl _ (fun n => -(r n : ℤ)) ht (h .gainMinus),
    gain_scale hl (fun n => 2 * (n : Time)) (fun _ => 0) (fun _ => le_rfl) (h .gainTwo),
    gain_scale hl _ (fun _ => 0) ht ?_⟩
  filter_upwards [hf, h .gainZero] with n hf hg
  exact (fresh_gain (r n) hf).trans hg

end TetrominoDeposition.Endgame.Triple.Physical
