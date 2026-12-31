/-
Le Chen. At least half of the panels are usable outside one exceptional event. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinSupply
public import TetrominoDeposition.Shells.Diameter.BinControl
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Diameter.Data

open Cell (AxisZ)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma bins_usable :
    ∃ K t₁ : ℝ, 1 ≤ K ∧ D.S.t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      ∀ (a : ℝ) (m : ℕ) (I : Finset ℤ),
      D.law.real {ω | ∃ p : ℕ → History,
        (∀ j < m, panel (a+j*t) t (D.read ω) (p j)) ∧
        (∀ j, j+1 < m → (p j).finish = (p (j+1)).start) ∧
        ⌊((p 0).start:ℝ)/D.W t⌋ ∈ I ∧
        (∑ j ∈ Finset.range m, (p j).cost D.v) ≤ m*D.B t ∧
        ¬ ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
          ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ K*D.W t ∧ -(K*D.B t) ≤ (p j).cost D.v} ≤
        I.card*Real.exp (-(m:ℝ)) := by
  obtain ⟨K,t₁,hK,ht₁,hs⟩ := D.bin_supply
  refine ⟨2*(4*K+4),t₁,by linarith only [hK],ht₁,?_⟩
  intro t ht a m I
  obtain ⟨Z,hZ,he⟩ := hs t ht a m
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht₁.trans ht))
  have hB := D.physical.pos t ht₀
  have hW : 0 < D.W t := pow_pos hB 2
  let E (i : ℤ) := {X : AxisZ | ∃ b : ℕ → ℤ, b 0 = i ∧
    K*m + (1/8)*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| <
      ∑ j ∈ Finset.range m, Z j (b j) X}
  have hb : D.μ.real (⋃ i ∈ I, E i) ≤ I.card*Real.exp (-(m:ℝ)) := by
    refine (measureReal_biUnion_finset_le I E).trans
      ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [hZ] with ω hω h
  obtain ⟨p,hp,hh,hi,hc,hbad⟩ := h
  refine mem_iUnion₂.mpr ⟨_,hi,binPath (D.W t) p,rfl,?_⟩
  exact lt_of_not_ge fun hu => hbad
    (bin_control (Z := fun j i => Z j i (D.read ω)) hW hB hK hω hp hh hc hu)

end TetrominoDeposition.Shells.Diameter.Data
