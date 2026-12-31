/-
Le Chen. Detect dependence on a fixed finite set of sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Stationary
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Topology.DenseEmbedding

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace

namespace TetrominoDeposition.Ages.Diagram

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {F : Profile ℝ × Ω → ℝ}

/-- Test the projection identity on a countable dense family. Only
countably many exceptional sets for the measurable versions occur. -/
lemma stationary_window (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω))) (J : Finset ℤ) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ᵐ ω ∂X.law, ω ∈ E ↔
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω) := by
  let π (P : Profile ℝ) (i : ℤ) := if i ∈ J then P i else 0
  have hp : Continuous π := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ J
    · simp only [π,ite_eq_left hi]
      exact continuous_apply i
    · simp only [π,ite_eq_right hi]
      exact continuous_const
  let d := denseSeq (Profile ℝ)
  let g (P : Profile ℝ) := (hm P).mk (fun ω => F (P,ω))
  have hg (P : Profile ℝ) : Measurable (g P) := (hm P).measurable_mk
  refine ⟨⋂ n, {ω | g (d n) ω = g (π (d n)) ω},
    MeasurableSet.iInter (fun _ => measurableSet_eq_fun (hg _) (hg _)),?_⟩
  have he (f : ℕ → Profile ℝ) : ∀ᵐ ω ∂X.law, ∀ n, F (f n,ω) = g (f n) ω :=
    ae_all_iff.mpr fun n => (hm (f n)).ae_eq_mk
  filter_upwards [hc,he d,he (π ∘ d)] with ω hω hd hd'
  rw [mem_iInter]
  constructor
  · intro h P Q hPQ
    have hx : (fun P => F (P,ω)) = (fun P => F (P,ω)) ∘ π :=
      (denseRange_denseSeq (Profile ℝ)).equalizer hω (hω.comp hp)
        (funext fun n => (hd n).trans ((h n).trans (hd' n).symm))
    have hy : π P = π Q := by
      funext i
      by_cases hi : i ∈ J
      · simp only [π,ite_eq_left hi,hPQ (show i ∈ (J : Set ℤ) from hi)]
      · simp only [π,ite_eq_right hi]
    exact (congrFun hx P).trans ((congrArg (fun R => F (R,ω)) hy).trans (congrFun hx Q).symm)
  · intro h n
    refine (hd n).symm.trans ((h (d n) (π (d n)) ?_).trans (hd' n))
    intro i hi
    exact (ite_eq_left (show i ∈ J from hi)).symm

lemma stationary_windows (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω)) :
    ∃ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ ω ∂X.law, ∀ᶠ n in atTop, ω ∈ E n) ∧
      ∀ n, ∃ J : Finset ℤ, ∀ᵐ ω ∂X.law, ω ∈ E n →
        ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω) := by
  let I (n : ℕ) := Finset.Icc (-n:ℤ) n
  choose E hE he using fun n => stationary_window hm hc (I n)
  refine ⟨E,hE,?_,fun n => ⟨I n,(he n).mono fun _ h => h.mp⟩⟩
  filter_upwards [hlocal,ae_all_iff.mpr he] with ω hω hw
  obtain ⟨J,hJ⟩ := hω
  have hu : Tendsto I atTop atTop := Finset.tendsto_Icc_neg
  filter_upwards [hu.eventually (eventually_ge_atTop J)] with n hn
  exact (hw n).mpr fun P Q hpq => hJ P Q (hpq.mono (Finset.coe_subset.mpr hn))

end TetrominoDeposition.Ages.Diagram
