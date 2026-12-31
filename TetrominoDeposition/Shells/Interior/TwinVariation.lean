/-
Le Chen. A single penalty bound for the whole variation of a bin record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinJoin
public import TetrominoDeposition.Shells.Diameter.BinUsable
public import TetrominoDeposition.Shells.Diameter.GridCover
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

open Diameter (binPath bin_contains bin_change grid grid_cover grid_card power_width_linear
  power_width_pos)

def twinBins (a t W : ℝ) (p : History) := binPath W (splicePanel p a t)
def jumpSize (b : ℕ → ℤ) (j : ℕ) : ℝ := |(b (j+1):ℝ)-b j|
def variation (m : ℕ) (b : ℕ → ℤ) : ℝ := ∑ j ∈ Finset.range m, jumpSize b j

variable {a t v W B L : ℝ} {X : AxisZ} {p : History} {m : ℕ}

lemma twin_variation (ht : 0 < t) (hW : 0 < W) (hc : Cutting X)
    (hp : panel a (m*t) X p) {Z : ℕ → ℤ → ℝ}
    (hZ : ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i ∧
      ∀ q, panel (a+j*t) t X q → (q.start:ℝ) ∈ Ico (i*W) (i*W+W) →
        |(q.displacement:ℝ)|/(2*W) - Z j i ≤ q.cost v/B)
    (hr : (∑ j ∈ Finset.range m, Z j (twinBins a t W p j)) ≤
      L*m + (1/8)*variation m (twinBins a t W p)) :
    variation m (twinBins a t W p)/4 - (L+1)*m ≤ p.cost v/B := by
  obtain ⟨h₁,h₂,h₃⟩ := twin_panel_sum hc ht hp v
  let b := twinBins a t W p
  have h (j : ℕ) (hj : j < m) :
      jumpSize b j/2 - 1/2 - Z j (b j) ≤ (splicePanel p a t j).cost v/B := by
    have hu := (hZ j hj (b j)).2 _ (h₁ _ hj) (bin_contains h₂ hW hj)
    have hd : jumpSize b j ≤ |((splicePanel p a t j).displacement:ℝ)|/W + 1 :=
      bin_change h₂ hW hj
    rw [mul_comm (2:ℝ) W,div_mul_eq_div_div] at hu
    linarith only [hu,hd]
  have hh := Finset.sum_le_sum (s := Finset.range m) fun j hj => h j (Finset.mem_range.mp hj)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.sum_div,h₃] at hh
  have h₀ : 0 ≤ variation m b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold b at hh h₀
  unfold variation at hr h₀ ⊢
  linarith only [hh,hr,h₀,Nat.cast_nonneg (α := ℝ) m]

def TwinControl (X : AxisZ) (a t v R W B L : ℝ) (m : ℕ) : Prop :=
  ∀ p, panel a (m*t) X p → p.start ∈ siteWindow 0 R →
    variation m (twinBins a t W p)/4 - L*m ≤ p.cost v/B

lemma twin_initial {K R : ℝ} (hK : 0 ≤ K) (hW : 0 < W) (hR : R ≤ m*W)
    (hc : Cutting X) (hp : panel a (m*t) X p) (hs : p.start ∈ siteWindow 0 (K*R)) :
    twinBins a t W p 0 ∈ grid (K*m+1) := by
  change ⌊((splicePanel p a t 0).start:ℝ)/W⌋ ∈ _
  rw [twin_panel_zero hc hp]
  refine (grid_cover hW ?_).1
  have hi : |(p.start:ℝ)| ≤ K*R := by simpa [siteWindow] using hs
  rw [add_sub_cancel_right,mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hR hK)

end TetrominoDeposition.Shells.Interior
