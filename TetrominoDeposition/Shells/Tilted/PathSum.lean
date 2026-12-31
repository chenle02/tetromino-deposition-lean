/-
Le Chen. The cost of a path over many panels pays for all its displacements. Book,
Chapter 16 (E:tt-bin-sum).
-/
module

public import TetrominoDeposition.Shells.Tilted.BinTail
public import TetrominoDeposition.Shells.Tilted.UniformBins
public import TetrominoDeposition.Shells.Diameter.BinPath
public import TetrominoDeposition.Shells.Diameter.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Variables (Scales)
open Diameter

universe u

lemma panels_separate {μ : Measure AxisZ} (hc : ClockLaw μ) {t : ℝ} (ht : 0 < t) (a : ℝ)
    (m : ℕ) (Z : ℕ → ℤ → AxisZ → ℝ) (hm : ∀ j b, Measurable (Z j b))
    (hr : ∀ (j : ℕ) b, (Region.mk (a+j*t) (a+j*t+t) univ).Local (Z j b))
    (b : ℕ → ℤ) : iIndepFun (fun j : Fin m => Z j (b j)) μ := by
  let R (j : Fin m) := Region.mk (a+(j:ℕ)*t) (a+(j:ℕ)*t+t) univ
  have hle (i j : Fin m) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  refine hc.separate _ R (fun _ => lt_add_of_pos_right _ ht) ?_ _ (fun _ => hm _ _)
    (fun _ => hr _ _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

/-- The sum over consecutive panels. -/
lemma sum_bound {m : ℕ} {a t W B K e : ℝ} {X : AxisZ} {w : ℝ} (hW : 0 < W)
    {Z : ℕ → ℤ → ℝ} (hZ : ∀ j < m, ∀ i : ℤ, ∀ p, panel (a+j*t) t X p →
      (p.start:ℝ) ∈ Ico (i*W) (i*W+W) → |(p.displacement:ℝ)|/(2*W) - Z j i ≤ p.cost w/B)
    {p : ℕ → History} (hp : ∀ j < m, panel (a+j*t) t X (p j))
    (hh : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start)
    (hs : (∑ j ∈ Finset.range m, Z j (binPath W p j)) ≤
      K*m + (1/8)*∑ j ∈ Finset.range m, |(binPath W p (j+1):ℝ)-binPath W p j| + e) :
    (∑ j ∈ Finset.range m, |((p j).displacement:ℝ)|/(4*W)) - ((K+1)*m + e) ≤
      ∑ j ∈ Finset.range m, (p j).cost w/B := by
  have h₁ := Finset.sum_le_sum (s := Finset.range m) fun j hj =>
    hZ j (Finset.mem_range.mp hj) _ _ (hp j (Finset.mem_range.mp hj))
      (bin_contains hh hW (Finset.mem_range.mp hj))
  have h₂ := Finset.sum_le_sum (s := Finset.range m) fun j hj =>
    bin_change hh hW (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h₂
  rw [Finset.sum_sub_distrib] at h₁
  let D := ∑ j ∈ Finset.range m, |((p j).displacement:ℝ)|/W
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have h₃ : (∑ j ∈ Finset.range m, |((p j).displacement:ℝ)|/(2*W)) = D/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  have h₄ : (∑ j ∈ Finset.range m, |((p j).displacement:ℝ)|/(4*W)) = D/4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  change _ ≤ D + _ at h₂
  rw [h₃] at h₁
  rw [h₄]
  linarith

/-- E:tt-bin-sum. All paths over m panels which start in the bins of I. -/
lemma path_sum {τ C t₁ : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ},
      Measurable f → ClockLaw (P.map f) → S.Physical v → S.t₀ ≤ t₁ →
      BinsWith τ C t₁ P f S (v 0) → ∀ t : ℝ, t₁ ≤ t →
      ∀ (a : ℝ) (m : ℕ) (I : Finset ℤ) (y : ℝ),
        P.real {ω | ¬ ∀ p : ℕ → History, (∀ j < m, panel (a+j*t) t (f ω) (p j)) →
          (∀ j, j+1 < m → (p j).finish = (p (j+1)).start) →
          ⌊((p 0).start:ℝ)/S.W t⌋ ∈ I →
          (∑ j ∈ Finset.range m, |((p j).displacement:ℝ)|/(4*S.W t)) - (K*m + y/τ) ≤
            ∑ j ∈ Finset.range m, (p j).cost (v 0)/S.B t} ≤
          I.card * Real.exp (-(m+y)) := by
  obtain ⟨K,hK,hs⟩ := list_tail.{0} hτ hC
  refine ⟨K+1,by linarith,?_⟩
  intro Ω _ P _ f S v hf hc hS ht₁ hb t ht a m I y
  have ht₀ : 0 < t := zero_lt_one.trans_le (hS.t₀_ge.trans (ht₁.trans ht))
  have hW : 0 < S.W t := pow_pos (hS.pos t ht₀) 2
  have hprob : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  choose Z hZ using fun (j : ℕ) (i : ℤ) => hb t ht (a+j*t) (i*S.W t)
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (hZ j i).2.2.2.2
  have hq := hs m I y Z (fun j _ i => ⟨(hZ j i).2.2.1,(hZ j i).2.2.2.1⟩)
    (panels_separate hc ht₀ a m Z (fun j i => (hZ j i).1) (fun j i => (hZ j i).2.1))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) hq
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hf.aemeasurable _)
  filter_upwards [hall] with ω hω hbad
  by_contra hgood
  refine hbad fun p hp hh hi => sum_bound hW (fun j _ i => (hω j i).2) hp hh ?_
  by_contra hlt
  exact hgood ⟨binPath (S.W t) p,hi,not_le.mp hlt⟩

end TetrominoDeposition.Shells.Tilted
