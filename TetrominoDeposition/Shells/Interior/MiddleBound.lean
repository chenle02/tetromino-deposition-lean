/-
Le Chen. Combine the two band failures with the ordinary and priced exceptions. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleEvent
public import TetrominoDeposition.Shells.Interior.ControlBand
public import TetrominoDeposition.Shells.Interior.CoverReads
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data)

variable {Ω : Type*} [MeasurableSpace Ω] {a t y w b b₀ b₁ h δ speed d : ℝ}
  {k : ℕ} {J : Set ℤ}

lemma middle_bound (D : Data Ω) (hk : 0 < k) (ht : 0 < t) (hj : J.Finite)
    (hδ : 0 < δ) (hh : 0 < h) (h₀ : b ≤ b₀) (h₁ : b₀ ≤ b₁)
    (hc : D.law.real {ω | ¬ Controlled a t y w b₁ speed d J (D.read ω)} ≤ δ)
    (hl : ∀ u : ℝ, D.law.real {ω | ¬ Light u (u+t/8) speed d J (D.read ω) k} ≤ δ)
    (hn : Narrow D.μ (a+t/3) (t/3) b₀ h (δ/(2*(k:ℝ)*k)) J) :
    ∃ E, Reads (fun X => ¬ Covered (2*k*k) h (Mid a t y w b X)) E ∧
      D.μ.real E ≤ 4*δ := by
  obtain ⟨A,hm,ha,hp⟩ := (middle_cuts a ht).event D hn hk hδ hh hj speed d y w
  obtain ⟨E,he⟩ := covered_reads (2*k*k) h a t y w b
  refine ⟨E,he,?_⟩
  rw [D.transport hm] at ha
  rw [D.transport he.1]
  let F := {ω | ¬ Controlled a t y w b₁ speed d J (D.read ω)}
  let G (u : ℝ) := {ω | ¬ Light u (u+t/8) speed d J (D.read ω) k}
  have hu : D.law.real ((F ∪ {ω | D.read ω ∈ A}) ∪ (G (a+t/8) ∪ G (a+3*t/4))) ≤ 4*δ := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hc ha))
      ((measureReal_union_le _ _).trans (add_le_add (hl _) (hl _)))).trans ?_)
    linarith
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hE
  by_contra h
  obtain ⟨hF,hG⟩ := not_or.mp h
  have hf : Controlled a t y w b₁ speed d J (D.read ω) := not_not.mp (not_or.mp hF).1
  have H := hp _ (D.cut _ hω.1) hω.2 hω.1 (not_not.mp (not_or.mp hG).1)
    (not_not.mp (not_or.mp hG).2) (fun p hu => hf p (own_mono hu h₁)) (not_or.mp hF).2
  obtain ⟨f,hf⟩ := H
  refine (he.2 _ hω.1).mp hE ⟨f,?_⟩
  rintro _ ⟨p,hu,rfl⟩
  exact hf _ ⟨p,own_mono hu h₀,rfl⟩

end TetrominoDeposition.Shells.Interior
