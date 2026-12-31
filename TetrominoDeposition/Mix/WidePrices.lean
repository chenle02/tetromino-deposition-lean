/-
Le Chen. A gain at prices on a mesh of any width gives the spatial difference. The width is
one half on the lattice scale for moderate sticky fractions, and large for small fractions.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.UniformMeetingClosure
public import TetrominoDeposition.Cell.SpatialLogClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {T : Time} {G : Set Ω}
  {u w δ J : ℝ} {n j : ℕ}

/-- The samples with a common input whose tie is just below the i-th price. -/
def widePrice (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u w : ℝ) (G : Set Ω) (j : ℕ)
    (i : ℤ) : Set Ω :=
  {ω | sameInput (N ω) (B ω) T j u ∧ ω ∈ G ∧
    0 < (i:ℝ)*w - diffScore N B T j u ω ∧ (i:ℝ)*w - diffScore N B T j u ω ≤ w}

/-- One more site gains δ times the probability of the i-th event, at every price. -/
def paysWide (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u w δ : ℝ) : Prop :=
  ∃ G : Set Ω, P.real Gᶜ ≤ 1/8 ∧ ∀ j : ℕ, 1 ≤ j → ∀ i : ℤ,
    δ * P.real (widePrice N B T u w G j i) ≤
      hinge P N B T (j+1) u ((i:ℝ)*w) - hinge P N B T j u ((i:ℝ)*w)

/-- The gain on all clocks with the fraction α, for every slope that is not negative. -/
def WidePay.{w'} (α : unitInterval) (T : Time) (w δ : ℝ) : Prop :=
  ∀ (Ω : Type w') [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ u : ℝ, 0 ≤ u → paysWide P N B T u w δ

def meshEnd (J w : ℝ) : ℕ := ⌈8*J/w⌉₊ + 2
def wideMesh (J w : ℝ) : Finset ℤ := Finset.Icc (-(meshEnd J w:ℤ)) (meshEnd J w)

lemma wideMesh_size (hw : 0 < w) (hJ : 0 ≤ J) : ((wideMesh J w).card : ℝ) ≤ 16*J/w + 7 := by
  have h₁ : (wideMesh J w).card = 2*meshEnd J w + 1 := by
    rw [wideMesh,Int.card_Icc]
    omega
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 8*J/w by positivity)
  rw [h₁]
  unfold meshEnd
  push_cast
  rw [show 16*J/w = 2*(8*J/w) by ring]
  linarith

lemma wideMesh_covers (hw : 0 < w) {X : ℝ} (hX : |X| ≤ 8*J + w) :
    ∃ i ∈ wideMesh J w, 0 < (i:ℝ)*w - X ∧ (i:ℝ)*w - X ≤ w := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hX
  have h₃ := Int.floor_le (X/w)
  have h₄ := Int.lt_floor_add_one (X/w)
  have hc := Nat.le_ceil (8*J/w)
  have e₁ : X/w ≤ 8*J/w + 1 := by
    rw [← div_self hw.ne',← add_div]
    exact div_le_div_of_nonneg_right h₂ hw.le
  have e₂ : -(8*J/w + 1) ≤ X/w := by
    rw [← div_self hw.ne',← add_div,← neg_div]
    exact div_le_div_of_nonneg_right h₁ hw.le
  refine ⟨⌊X/w⌋+1,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
  · have : (-(meshEnd J w:ℤ):ℝ) < ((⌊X/w⌋+1+1 : ℤ):ℝ) := by
      unfold meshEnd
      push_cast
      linarith
    have : -(meshEnd J w:ℤ) < ⌊X/w⌋+1+1 := by exact_mod_cast this
    omega
  · have : ((⌊X/w⌋+1 : ℤ):ℝ) ≤ ((meshEnd J w : ℤ):ℝ) := by
      unfold meshEnd
      push_cast
      linarith
    exact_mod_cast this
  · push_cast
    linarith [(div_lt_iff₀ hw).mp h₄]
  · push_cast
    linarith [(le_div_iff₀ hw).mp h₃]

lemma wide_covered (h : MarkedClocks α P N B) (hw : 0 < w) (hG : P.real Gᶜ ≤ 1/8)
    (hm : P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hJ : siteSpread P N B T u j ≤ J) :
    1/2 ≤ ∑ i ∈ wideMesh J w, P.real (widePrice N B T u w G j i) := by
  let X := diffScore N B T j u
  let A := {ω | ¬sameInput (N ω) (B ω) T j u}
  let D := {ω | 8*J+w < |X ω|}
  let H := widePrice N B T u w G j
  let E := ⋃ i ∈ wideMesh J w, H i
  have hs : univ ⊆ (A ∪ Gᶜ) ∪ D ∪ E := by
    intro ω _
    by_cases ha : ω ∈ A
    · exact .inl (.inl (.inl ha))
    by_cases hg : ω ∈ G
    · by_cases hd : ω ∈ D
      · exact .inl (.inr hd)
      obtain ⟨i,hi,hx⟩ := wideMesh_covers hw (le_of_not_gt (show ¬8*J+w < |X ω| from hd))
      exact .inr (mem_iUnion₂.mpr ⟨i,hi,not_not.mp ha,hg,hx⟩)
    exact .inl (.inl (.inr hg))
  have hp : 0 ≤ J := (spread_nonneg _ _ _ _ _ _).trans hJ
  have hd : P.real D ≤ 1/8 :=
    absolute_tail (diff_mean h T j u).1 (by positivity) (hJ.trans (by linarith))
  have he : P.real E ≤ ∑ i ∈ wideMesh J w, P.real (H i) := measureReal_biUnion_finset_le _ _
  have h' := (measureReal_mono (μ:=P) hs).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h'
  change P.real A ≤ 1/4 at hm
  change 1/2 ≤ ∑ i ∈ wideMesh J w, P.real (H i)
  linarith [measureReal_union_le (μ:=P) (A ∪ Gᶜ) D,measureReal_union_le (μ:=P) A Gᶜ]

def wideSweep (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (T : Time) (u w J : ℝ) (j : ℕ) :=
  ∑ i ∈ wideMesh J w, hinge P N B T j u ((i:ℝ)*w)

lemma wide_step (h : MarkedClocks α P N B) (hw : 0 < w) (hd : 0 ≤ δ) (hG : P.real Gᶜ ≤ 1/8)
    (hm : P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hJ : siteSpread P N B T u j ≤ J)
    (hp : ∀ i : ℤ, δ * P.real (widePrice N B T u w G j i) ≤
      hinge P N B T (j+1) u ((i:ℝ)*w) - hinge P N B T j u ((i:ℝ)*w)) :
    δ/2 ≤ wideSweep P N B T u w J (j+1) - wideSweep P N B T u w J j := by
  have hh := mul_le_mul_of_nonneg_left (wide_covered h hw hG hm hJ) hd
  rw [Finset.mul_sum] at hh
  unfold wideSweep
  rw [← Finset.sum_sub_distrib]
  push_cast
  exact le_trans (by linarith) (hh.trans (Finset.sum_le_sum fun i _ => hp i))

lemma wide_upper (h : MarkedClocks α P N B) (hw : 0 < w) (T : Time) (u : ℝ) (n : ℕ) :
    let J := siteSpread P N B T u n
    wideSweep P N B T u w J n - wideSweep P N B T u w J 1 ≤ (16*J/w + 7)*J := by
  intro J
  have hp : 0 ≤ J := spread_nonneg _ _ _ _ _ _
  unfold wideSweep
  rw [← Finset.sum_sub_distrib]
  refine le_trans (b:=∑ _i ∈ wideMesh J w, J) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨_,ha⟩ := price_envelope h T u ((i:ℝ)*w) n
    obtain ⟨hb,_⟩ := price_envelope h T u ((i:ℝ)*w) 1
    unfold J
    linarith
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (wideMesh_size hw hp) hp

/-- The sum of the gains over the separations below n. -/
theorem wide_spread (h : MarkedClocks α P N B) (hw : 0 < w) (hd : 0 ≤ δ) (hn : 1 ≤ n)
    (hm : ∀ j : ℕ, 1 ≤ j → j < n → P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hp : paysWide P N B T u w δ) :
    let J := siteSpread P N B T u n
    w*δ*((n:ℝ)-1) ≤ 32*(J*(J+w)) := by
  intro J
  obtain ⟨G,hG,hp⟩ := hp
  have hJ : 0 ≤ J := spread_nonneg _ _ _ _ _ _
  have hs := (sum_steps (wideSweep P N B T u w J) n hn (r:=δ/2) fun j hj hjn =>
    wide_step h hw hd hG (hm j hj hjn) (spread_mono h T u hj hjn.le) (hp j hj)).trans
      (wide_upper h hw T u n)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*w by positivity)
  have e : 2*w*((16*J/w+7)*J) = 32*J*J + 14*w*J := by
    field_simp
    ring
  change 2*w*(((n:ℝ)-1)*(δ/2)) ≤ 2*w*((16*J/w+7)*J) at hs'
  rw [e] at hs'
  nlinarith [mul_nonneg hw.le hJ]

/-- The constants of the gain at a tie do not depend on the fraction. -/
theorem narrow_pay : ∃ c t₀ : ℝ, 0 < c ∧ 2 ≤ t₀ ∧ ∀ (α : unitInterval) (T : Time), t₀ ≤ (T:ℝ) →
    WidePay.{v} α T (1/2) (c * (α:ℝ) / Real.log (2+(T:ℝ))^2) := by
  obtain ⟨c,C,hc,_,hf⟩ := tieGain.{v} 1 zero_lt_one
  refine ⟨c/2,max 2 (8*C),by positivity,le_max_left _ _,?_⟩
  intro α T ht Ω _ P _ N B h u hu
  obtain ⟨hT,hC⟩ := max_le_iff.mp ht
  obtain ⟨G,_,hg,hg'⟩ := hf α Ω P N B h T (by exact_mod_cast hT)
  refine ⟨G,hg.trans ?_,?_⟩
  · rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ (show 0 < (T:ℝ) by linarith)]
    linarith
  intro j hj i
  have he := (hg' j (by omega)).2.2 u ((i:ℝ)*(1/2)) (1/2) hu (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
  refine le_trans (le_of_eq ?_) he
  unfold widePrice
  ring

end TetrominoDeposition.Mix
