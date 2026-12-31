/-
Le Chen. T:sh-order, SQ3 unit W7 proved: the laws of two successive slabs and what the
doubling takes from them. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.TwoSlabsTarget
public import TetrominoDeposition.Sh.Twin.Separated
public import TetrominoDeposition.Sh.Twin.First
public import TetrominoDeposition.Endgame.FirstSupplyClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

namespace Twin

/-- The coordinates of a pinned profile are integrable, by its oscillation. -/
lemma pinned_integrable {σ : Gaussian.Law} (hp : Offers.Pinned σ) (ho : Oscillation σ) (j : ℤ) :
    Integrable (fun X : Profile ℝ => X j) σ := by
  obtain ⟨K, -, h⟩ := ho 1 le_rfl
  have hi := Triple.Separation.moment_one (h (j.natAbs + 1) (by omega) 0)
  refine hi.mono' (measurable_pi_apply j).aestronglyMeasurable (hp.mono fun X hX => ?_)
  have hj : j ∈ Gaussian.radius (j.natAbs + 1) := by
    rw [Gaussian.radius, Finset.mem_Icc]
    omega
  have := Finset.le_sup' (fun i : ℤ => |X (0 + i) - X 0|) hj
  simp only [hX, zero_add, sub_zero] at this
  simpa only [Real.norm_eq_abs, Gaussian.oscillation, hX, zero_add, sub_zero] using this

end Twin

open Twin

/-- Unit W7. -/
theorem twoSlabs : TwoSlabs.{u} := by
  intro ρ hρ v b A C c t₀ _ _ _ hb σ _ hσp hσo hσi hσg hσc ν _ d _ hw hνg hνc ε hε β r
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨Ω₀, _, P₀, _, N₀, h₀⟩ := ex
    refine ⟨twoSlabLaws ρ v ν r P₀ N₀, probable ρ v r, ?_⟩
    intro Ω _ P _ N hN
    have e := laws_eq (ν := ν) (v := v) hN h₀ hρ r
    refine ⟨e, ?_⟩
    rw [← e]
    refine ⟨second_slab hN hρ hw.1 r, age_cov hN hρ r, fun hT => ⟨fun d₀ e' hd he => ⟨?_, ?_⟩,
      gains hN hρ hT hνg r, endpoints hN hρ hw r, losses hN hρ hT hb hνc hw.1 hε,
      ages hN hρ r, cuts hN hρ hT hb hνc hε, separated hN hρ hT hb hw hνg hνc hε⟩⟩
    · have h := first hN hρ hT hb (pinned_integrable hσp hσo) hσg hσc hd he
      have hs : (fun n : ℕ => (σ.prod P).map fun w => Ages.repin (run ρ (N w.2) full 0 w.1 n)) =
          fun _ => σ := funext fun n => (hσi Ω P N hN n).map_eq
      rwa [hs] at h
    · exact first hN hρ hT hb (walk_integrable hw) hνg hνc hd he
  · refine ⟨twoSlabLaws ρ v ν r (Measure.dirac ()) (fun _ _ _ => 0), probable ρ v r, ?_⟩
    intro Ω _ P _ N hN
    exact (ex ⟨Ω, inferInstance, P, inferInstance, N, hN⟩).elim

end TetrominoDeposition.Sh
