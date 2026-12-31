/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Use the
single-bin bound with independent increments on consecutive slabs. Adapted from Shells,
Diameter.BinSupply, Interior.TwinVariation, Interior.TwinSupply, Interior.TwinFloor.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofPanels
public import TetrominoDeposition.Sh.UprightInteriorProofModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section BinSupply

namespace Data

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
          |(p.displacement:ℝ)|/(2*D.W t) - Z j i (D.read ω) ≤ p.bandCost D.v/D.B t) ∧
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

end Data

end BinSupply

section TwinVariation

variable {a t v W B L : ℝ} {X : AxisZ} {p : History} {m : ℕ}

lemma twin_variation (ht : 0 < t) (hW : 0 < W) (hc : Cutting X)
    (hp : panel a (m*t) X p) {Z : ℕ → ℤ → ℝ}
    (hZ : ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i ∧
      ∀ q, panel (a+j*t) t X q → (q.start:ℝ) ∈ Ico (i*W) (i*W+W) →
        |(q.displacement:ℝ)|/(2*W) - Z j i ≤ q.bandCost v/B)
    (hr : (∑ j ∈ Finset.range m, Z j (twinBins a t W p j)) ≤
      L*m + (1/8)*variation m (twinBins a t W p)) :
    variation m (twinBins a t W p)/4 - (L+1)*m ≤ p.bandCost v/B := by
  obtain ⟨h₁,h₂,h₃⟩ := twin_panel_sum hc ht hp v
  let b := twinBins a t W p
  have h (j : ℕ) (hj : j < m) :
      jumpSize b j/2 - 1/2 - Z j (b j) ≤ (splicePanel p a t j).bandCost v/B := by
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
    variation m (twinBins a t W p)/4 - L*m ≤ p.bandCost v/B

end TwinVariation

section TwinSupply

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_supply {K : ℝ} (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ D.S.t₀ ≤ r ∧ ∀ (m : ℕ), 0 < m → ∀ t, r ≤ t → ∀ a,
      D.law.real {ω | ¬ TwinControl (D.read ω) a t D.v (K*D.W (m*t))
        (D.W t) (D.B t) L m} ≤ twinRate K m := by
  obtain ⟨C,r,hC,hr,hb⟩ := D.bin_supply
  refine ⟨C+1,r,by positivity,hr,?_⟩
  intro m hm t ht a
  obtain ⟨Z,hZ,he⟩ := hb t ht a m
  have h₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hr.trans ht))
  have hW := power_width_pos D.physical h₀
  have hR : D.W (m*t) ≤ m*D.W t := by
    have ht' := le_mul_of_one_le_left h₀.le (Nat.one_le_cast.mpr hm)
    have hu := power_width_linear D.physical (hr.trans ht) ht'
    rwa [mul_div_cancel_right₀ _ h₀.ne'] at hu
  let I := Diameter.grid (K*m+1)
  let E (i : ℤ) := {X : AxisZ | ∃ b : ℕ → ℤ, b 0 = i ∧
    C*m + (1/8)*variation m b < ∑ j ∈ Finset.range m, Z j (b j) X}
  have hu : D.μ.real (⋃ i ∈ I, E i) ≤ twinRate K m := by
    refine (measureReal_biUnion_finset_le I E).trans
      ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (grid_card (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [D.support,hZ] with ω hω hz
  intro hbad
  by_contra hn
  apply hbad
  intro p hp hs
  have hi := twin_initial hK hW hR (D.cut _ hω.1) hp hs
  refine twin_variation (Z := fun j i => Z j i (D.read ω)) h₀ hW (D.cut _ hω.1) hp hz ?_
  exact le_of_not_gt fun hu => hn (mem_iUnion₂.mpr ⟨_,hi,_,rfl,hu⟩)

end TwinSupply

section TwinFloor

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_floor {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ T : ℝ in atTop, ∀ a,
      D.law.real {ω | ¬ PanelFloor (D.read ω) a T D.v (K*D.W T) (H*D.B T)} ≤ δ := by
  obtain ⟨L,r,hL,hr,hs⟩ := twin_supply D hK
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((twin_rate_small K).eventually (gt_mem_nhds hδ))).exists
  refine ⟨L*m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((m:ℝ)*r)] with T hT
  intro a
  have hm₀ : (0:ℝ) < m := by positivity
  let t := T/m
  have heq : (m:ℝ)*t = T := mul_div_cancel₀ T hm₀.ne'
  have hr' : r ≤ t := (le_div_iff₀ hm₀).mpr ((mul_comm r (m:ℝ)).trans_le hT)
  have ht := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hr.trans hr'))
  have htT : t ≤ T := (le_mul_of_one_le_left ht.le (Nat.one_le_cast.mpr hm)).trans_eq heq
  refine (measureReal_mono ?_).trans ((hs m hm t hr' a).trans he.le)
  intro ω hbad h
  change TwinControl _ _ _ _ _ _ _ _ _ at h
  rw [TwinControl,heq] at h
  apply hbad
  intro p hp hw
  have hu := h p hp hw
  have hn : 0 ≤ variation m (twinBins a t (D.W t) p) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlow : -(L*m) ≤ p.bandCost D.v / D.B t := by linarith only [hu,hn]
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (D.physical.mono ht (ht.trans_le htT) htT)
    (neg_nonpos.mpr (by positivity : 0 ≤ L*(m:ℝ)))).trans
    ((le_div_iff₀ (D.physical.pos _ ht)).mp hlow)

lemma TwinControl.bound {K L t v a B R W : ℝ} {m : ℕ} {X : AxisZ} {p : History}
    (h : TwinControl X a t v R W B L m) (hB : 0 < B)
    (hp : panel a (m*t) X p) (hs : p.start ∈ siteWindow 0 R) (hu : p.bandCost v ≤ K*m*B) :
    variation m (twinBins a t W p) ≤ 4*(K+L)*m := by
  linarith only [h p hp hs,(div_le_iff₀ hB).mpr hu]

end TwinFloor

end TetrominoDeposition.Shells.Interior.BarIn
