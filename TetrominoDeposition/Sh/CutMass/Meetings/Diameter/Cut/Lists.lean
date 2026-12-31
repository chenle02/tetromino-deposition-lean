/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: BinControl, BinSupply, BinUsable. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab bin_contains bin_average bin_change binPath bin_lists)

universe u

section

lemma bin_control {m : ℕ} {a t v W B K : ℝ} {X : AxisZ}
    (hW : 0 < W) (hB : 0 < B) (hK : 0 < K)
    {Z : ℕ → ℤ → ℝ} (hZ : ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i ∧
      ∀ p, panel (a+j*t) t X p → (p.start:ℝ) ∈ Ico (i*W) (i*W+W) →
        |(p.displacement:ℝ)|/(2*W) - Z j i ≤ cost v p/B)
    {p : ℕ → History} (hp : ∀ j < m, panel (a+j*t) t X (p j))
    (hh : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start)
    (hc : (∑ j ∈ Finset.range m, cost v (p j)) ≤ m*B)
    (hs : (∑ j ∈ Finset.range m, Z j (binPath W p j)) ≤
      K*m + (1/8)*∑ j ∈ Finset.range m, |(binPath W p (j+1):ℝ)-binPath W p j|) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
      ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ 2*(4*K+4)*W ∧
        -(2*(4*K+4)*B) ≤ cost v (p j) := by
  let d (j : ℕ) := |((p j).displacement:ℝ)|/W
  let c (j : ℕ) := cost v (p j)/B
  let e (j : ℕ) := Z j (binPath W p j)
  have hd (j : ℕ) (_ : j < m) : 0 ≤ d j := div_nonneg (abs_nonneg _) hW.le
  have he (j : ℕ) (hj : j < m) : 0 ≤ e j := (hZ j hj _).1
  have hu (j : ℕ) (hj : j < m) : d j/2-e j ≤ c j := by
    unfold d
    rw [← div_mul_eq_div_div,mul_comm W]
    exact (hZ j hj _).2 (p j) (hp j hj) (bin_contains hh hW hj)
  have hcost : (∑ j ∈ Finset.range m, c j) ≤ m := by
    unfold c
    rw [← Finset.sum_div,div_le_iff₀ hB]
    exact hc
  have hsum : (∑ j ∈ Finset.range m, e j) ≤
      K*m + (1/8)*∑ j ∈ Finset.range m, (d j+1) := by
    exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ hj => bin_change hh hW (Finset.mem_range.mp hj))) (by positivity)))
  obtain ⟨J,hJ,hcard,hgood⟩ := bin_average hK hd he hu hcost hsum
  refine ⟨J,hJ,hcard,fun j hj => ⟨(div_le_iff₀ hW).mp (hgood j hj).1,?_⟩⟩
  rw [← neg_mul]
  exact (le_div_iff₀ hB).mp (hgood j hj).2

end

namespace Data

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

private lemma bin_separate {t : ℝ} (ht : 0 < t) (a : ℝ) (m : ℕ)
    (Z : ℕ → ℤ → AxisZ → ℝ) (hm : ∀ j b, Measurable (Z j b))
    (hr : ∀ (j : ℕ) b, (Region.mk (a+j*t) (a+j*t+t) univ).Local (Z j b))
    (b : ℕ → ℤ) : iIndepFun (fun j : Fin m => Z j (b j)) D.μ := by
  let R (j : Fin m) := Region.mk (a+(j:ℕ)*t) (a+(j:ℕ)*t+t) univ
  have hle (i j : Fin m) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ ht) ?_ _ (fun _ => hm _ _)
    (fun _ => hr _ _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

lemma bin_supply :
    ∃ K t₁ : ℝ, 0 < K ∧ D.S.t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (m : ℕ),
      ∃ Z : ℕ → ℤ → AxisZ → ℝ,
        (∀ᵐ ω ∂D.law, ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i (D.read ω) ∧
          ∀ p, panel (a+j*t) t (D.read ω) p →
          (p.start:ℝ) ∈ Ico (i*D.W t) (i*D.W t+D.W t) →
          |(p.displacement:ℝ)|/(2*D.W t) - Z j i (D.read ω) ≤ cost D.v p/D.B t) ∧
        ∀ i : ℤ, D.μ.real {X | ∃ b : ℕ → ℤ, b 0 = i ∧
          K*m + (1/8)*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| <
          ∑ j ∈ Finset.range m, Z j (b j) X} ≤ Real.exp (-(m:ℝ)) := by
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hb⟩ := D.bins
  obtain ⟨K,hK,hs⟩ := bin_lists.{0} hτ hC
  refine ⟨K,t₁,hK,ht₁,?_⟩
  intro t ht a m
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht₁.trans ht))
  choose Z hZ using fun (j : ℕ) (i : ℤ) => hb t ht (a+j*t) (i*D.W t)
  refine ⟨Z,?_,?_⟩
  · have ha := ae_all_iff.mpr fun j => ae_all_iff.mpr fun b => (hZ j b).2.2.2.2
    filter_upwards [ha] with ω hω j _ b using hω j b
  intro i
  exact hs m i Z (fun j _ b => ⟨(hZ j b).2.2.1,(hZ j b).2.2.2.1⟩)
    (D.bin_separate ht₀ a m Z (fun j b => (hZ j b).1) (fun j b => (hZ j b).2.1))

end

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma bins_usable :
    ∃ K t₁ : ℝ, 1 ≤ K ∧ D.S.t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      ∀ (a : ℝ) (m : ℕ) (I : Finset ℤ),
      D.law.real {ω | ∃ p : ℕ → History,
        (∀ j < m, panel (a+j*t) t (D.read ω) (p j)) ∧
        (∀ j, j+1 < m → (p j).finish = (p (j+1)).start) ∧
        ⌊((p 0).start:ℝ)/D.W t⌋ ∈ I ∧
        (∑ j ∈ Finset.range m, cost D.v (p j)) ≤ m*D.B t ∧
        ¬ ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
          ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ K*D.W t ∧ -(K*D.B t) ≤ cost D.v (p j)} ≤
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

end

end Data

end TetrominoDeposition.Sh.Ramp.Cut
