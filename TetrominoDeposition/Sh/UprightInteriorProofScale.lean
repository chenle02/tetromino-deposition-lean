/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Choose a
tolerance before the lists and sum errors over a fixed number of slices. Adapted from Shells,
Interior.CylThreshold, Interior.CylScale, Interior.CylTotal.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSlice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section CylThreshold

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

/-- First choose the diameter allowance with the close-pair estimate.
Only then choose the slack giving this diameter. -/
lemma cyl_threshold (he : ExteriorTest D.μ) (hc : PairControl D.law D.read D.S D.v)
    (hf : CloseLimit D.μ D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    {K δ H : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hH : 0 < H) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ ≤ H ∧
      ∀ᶠ l : ℝ in atTop, ∀ a T s : ℝ, Slice a T s l → ∀ y : ℤ, ∀ W w b : ℝ,
        w ≤ K*D.W l → b ≤ η*D.B l → ∀ m : ℕ, ∀ e : Fin m → ℤ × ℤ, ∀ r : Fin m → ℝ,
          D.law.real {ω | SliceFail a T y W w b s l (ρ*D.W l) e r (D.read ω)} ≤ 3*δ := by
  obtain ⟨R,_,hr⟩ := hc K hK δ hδ
  obtain ⟨ρ₀,hρ₀,hρ⟩ := hf (max K R) (hK.trans (le_max_left _ _)) δ hδ
  let ρ := min H ρ₀
  have hp : 0 < ρ := lt_min hH hρ₀
  obtain ⟨M,hM,hg⟩ := ((eventually_gt_atTop 0).and (hl K hK ρ δ hp hδ)).exists
  let x := (M:ℝ)^(-(1:ℝ)/2)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨min 1 x,ρ,lt_min zero_lt_one hx,hp,min_le_left _ _,?_⟩
  filter_upwards [hr,hρ ρ ⟨hp,min_le_right _ _⟩,hg] with l hcost hclose hwide
  intro a T s hs y W w b hw hb m e r
  have hB := D.physical.pos _ hs.pos
  have h₁ := hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le)
  rw [one_mul] at h₁
  have h₂ := hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le)
  refine cyl_chance D he hs hw h₁ hδ.le h₂ ?_ (hcost s y) (hclose s y) e r
  intro n f hh
  exact hwide s y n f (fun i => ⟨le_trans (hh i).1 hw,le_trans (hh i).2 hw⟩)

end CylThreshold

section CylScale

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma cyl_scale (he : ExteriorTest D.μ) (hc : PairControl D.law D.read D.S D.v)
    (hf : CloseLimit D.μ D.S D.v) (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    {A d δ H : ℝ} {n : ℕ} (hn : 0 < n) (hd : d < A) (hδ : 0 < δ) (hH : 0 < H) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ T : ℝ in atTop, ∃ h : ℝ, h ≤ H*D.W T ∧
      ∀ a s : ℝ, Slice a T s (T/n) → ∀ y : ℤ,
      ∀ m : ℕ, ∀ e : Fin m → ℤ × ℤ, ∀ r : Fin m → ℝ,
        D.law.real {ω | SliceFail a T y (A*D.W T) ((A-d)*D.W T) (σ*D.B T)
          s (T/n) h e r (D.read ω)} ≤ 3*δ := by
  let K := max 1 ((A-d)*n)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨η,ρ,hη,hρ,hρ',hz⟩ := cyl_threshold D he hc hf hl hK hδ hH
  refine ⟨η*((n:ℝ)^(-(1:ℝ)/2)),by positivity,?_⟩
  filter_upwards [(exit_div hn).eventually hz,(exit_div hn).eventually
    (eventually_ge_atTop D.S.t₀)] with T h ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hT,hB⟩ := specialize_slack D.physical hn' ht
  have hl₀ := div_pos hT (by positivity : (0:ℝ) < n)
  have ht' := div_le_self hT.le hn'
  have hw := power_width_linear D.physical ht ht'
  rw [div_div_cancel₀ hT.ne'] at hw
  have hp := power_width_pos D.physical hl₀
  have h₁ : (A-d)*D.W T ≤ K*D.W (T/n) := by
    refine (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hd.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  have h₂ := mul_le_mul_of_nonneg_left hB hη.le
  rw [← mul_assoc] at h₂
  refine ⟨ρ*D.W (T/n),mul_le_mul hρ' (power_width_mono D.physical hl₀ ht') hp.le hH.le,?_⟩
  intro a s hs y m e r
  exact h a T s hs y _ _ _ h₁ h₂ m e r

end CylScale

section CylTotal

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {n m : ℕ} {a T y W w b l h H β ξ δ : ℝ} {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}

lemma cyl_total (hl : 0 < l) (hn : n*l = T) (hn' : 0 < n)
    (hb : 2*l < β*T) (hh : h ≤ H) (hξ : ξ/4 + n*(3*δ) ≤ ξ)
    (hu : D.law.real {ω | ¬ ∀ i : Fin n,
      ExitPiece (edge a l i) l y W w (D.read ω)} ≤ ξ/4)
    (hv : ∀ i : Fin n, D.law.real {ω |
      SliceFail a T y W w b (edge a l i) l h e r (D.read ω)} ≤ 3*δ) :
    D.law.real {ω | Fail a T y W w b H (β*T) e r (D.read ω)} ≤ ξ := by
  let A := {ω | ¬ ∀ i : Fin n, ExitPiece (edge a l i) l y W w (D.read ω)}
  let B := fun i : Fin n => {ω | SliceFail a T y W w b (edge a l i) l h e r (D.read ω)}
  have hB : D.law.real (⋃ i, B i) ≤ n*(3*δ) := by
    refine (measureReal_iUnion_fintype_le B).trans
      ((Finset.sum_le_sum (fun i _ => hv i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hz := (measureReal_union_le A (⋃ i, B i) (μ := D.law)).trans
    ((add_le_add hu hB).trans hξ)
  refine le_trans ?_ hz
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hf
  by_cases ha : ω ∈ A
  · exact .inl ha
  right
  by_contra hm
  refine cyl_together (D.cut _ hω.1) hl hn hn' hb hh ?_ hf
  intro i
  by_contra hi
  exact hm (mem_iUnion.mpr ⟨i,(not_not.mp ha) i,hi⟩)

end CylTotal

end TetrominoDeposition.Shells.Interior.BarIn
