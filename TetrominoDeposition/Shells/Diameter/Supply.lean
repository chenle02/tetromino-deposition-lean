/-
Le Chen. Uniform panel estimates for the two sorts of tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Compare
public import TetrominoDeposition.Shells.Diameter.BinUsable
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- The two uses of line estimates at panel length t.
The constants are uniform over all the frames of that length. -/
def Tests (D : Data Ω) (F : Frame) (d p : ℝ) : Prop :=
  ∀ j i, ∃ E, Reads (F.success d j i) E ∧
    (F.region d j i).Local (fun X => X ∈ E) ∧
    (F.region d j i).Increasing E ∧ p ≤ D.μ.real E

def Rare (D : Data Ω) (F : Frame) : Prop :=
  D.law.real {ω | ¬ F.usable (D.read ω)} ≤
    F.boxes.card * Real.exp (-(F.m:ℝ))

end Frame

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma panel_supply :
    ∃ (K d p t₀ : ℝ) (N : ℕ), 1 ≤ K ∧ 1 ≤ d ∧ 0 < p ∧ D.S.t₀ ≤ t₀ ∧
      0 < N ∧ 2*d < (N:ℝ) ∧
      ∀ F : Frame, F.S = D.S → F.v = D.v → F.K = K → t₀ ≤ F.t →
        Frame.Tests D F d p ∧ Frame.Rare D F := by
  obtain ⟨K,t₁,hK,ht₁,hbin⟩ := D.bins_usable
  obtain ⟨d,p,t₂,hd,hp,ht₂,htest⟩ := D.gain (K+4) (K+5)
    (by linarith only [hK]) (by linarith only [hK])
  obtain ⟨N,hN⟩ := exists_nat_gt (2*d)
  refine ⟨K,d,p,max t₁ t₂,N,hK,by linarith only [hK,hd],hp,ht₁.trans (le_max_left _ _),
    Nat.cast_pos.mp (show (0:ℝ) < N by linarith only [hK,hd,hN]),hN,?_⟩
  intro F hS hv hk ht
  constructor
  · intro j i
    unfold Frame.success Frame.region Frame.W
    rw [hS,hv,hk]
    exact htest F.t ((le_max_right _ _).trans ht) _ _
  · refine le_trans ?_ (hbin F.t ((le_max_left _ _).trans ht) F.u F.m F.boxes)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change ¬ F.usable (D.read ω) at hω
    unfold Frame.usable Frame.W Frame.b at hω
    rw [hS,hv,hk] at hω
    simp only [not_forall] at hω
    obtain ⟨q,hq,hj,hi,hc,hn⟩ := hω
    exact ⟨q,hq,hj,hi,hc,hn⟩

end Data

end TetrominoDeposition.Shells.Diameter
