/-
Le Chen. The recovery of one counted site: the change of a slab on success and the redraw on
failure, with one budget. Book, Chapter 15 (in the proof of L:fixed-count).
-/
module

public import TetrominoDeposition.Cell.SiteChangeClosure
public import TetrominoDeposition.Cell.SiteSlabClosure
public import TetrominoDeposition.Cell.SiteReturnClosure
public import TetrominoDeposition.Cell.SiteRedrawClosure
public import TetrominoDeposition.Cell.SlabClosure
public import TetrominoDeposition.Cell.RangeCoverClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Redraw FixedCount

universe u

namespace SiteRecover

lemma budget_mono {A A' x : ℝ} (hA : 0 ≤ A) (h : A ≤ A') (hx : 0 ≤ x) :
    budget A x ≤ budget A' x := by
  refine Nat.ceil_mono ?_
  have g : (1+x)^A ≤ (1+x)^A' := Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have g' : 0 ≤ (1+x)^A := by positivity
  have hA' : 0 ≤ A' := hA.trans h
  gcongr

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

lemma charge_mono {S S' : Set Ω} {Z : Ω → ℕ} {d d' : ℕ} (j : ℕ) (hS : S ⊆ S') (hd : d ≤ d') :
    FixedCount.charge μ S Z d j ≤ FixedCount.charge μ S' Z d' j := by
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ S
  · rw [indicator_of_mem hw, indicator_of_mem (hS hw)]
    have : (d:ℝ≥0∞) ≤ d' := by exact_mod_cast hd
    gcongr
  · rw [indicator_of_notMem hw]; exact bot_le

/-- A list of pieces filled up with the empty set. -/
def pad {d : ℕ} (S : Fin d → Set Ω) (d' : ℕ) (q : Fin d') : Set Ω :=
  if h : q.1 < d then S ⟨q.1,h⟩ else ∅

omit [MeasurableSpace Ω] in
lemma pad_all {d d' : ℕ} {S : Fin d → Set Ω} {p : Set Ω → Prop} (h₀ : p ∅) (h : ∀ q, p (S q))
    (q : Fin d') : p (pad S d' q) := by
  unfold pad
  split
  · exact h _
  · exact h₀

omit [MeasurableSpace Ω] in
lemma pad_union {d d' : ℕ} (hd : d ≤ d') {S : Fin d → Set Ω} {w : Ω} :
    (∃ q, w ∈ pad S d' q) ↔ ∃ q, w ∈ S q := by
  constructor
  · rintro ⟨q,hq⟩
    unfold pad at hq
    split at hq
    · exact ⟨_,hq⟩
    · exact absurd hq (notMem_empty _)
  · rintro ⟨q,hq⟩
    refine ⟨⟨q.1,q.2.trans_le hd⟩,?_⟩
    rw [pad, dite_eq_left q.2]
    exact hq

lemma charge_empty (Z : Ω → ℕ) (d j : ℕ) (E : Set Ω) : FixedCount.charge μ (E ∩ ∅) Z d j = 0 := by
  simp [FixedCount.charge]

end SiteRecover

open SiteRecover

/-- The two halves give the recovery of one site. -/
theorem site_recovery {α : unitInterval} (hC : SiteChange.{u} α) (hD : SiteRedraw.{u} α) :
    FixedSiteRecovery.{u} α := by
  obtain ⟨η,hη,hη1,hC⟩ := hC
  obtain ⟨P₀,hP₀,hC⟩ := hC (η/4) (by linarith) (by linarith)
  refine ⟨η,η/4,P₀,hη,hη1,by linarith,by linarith,hP₀,fun P hP j => ?_⟩
  obtain ⟨c₁,K,c,A₁,B,H,hc₁,hK,hc,hA₁,hB,hH,hC⟩ := hC P hP
  obtain ⟨A₂,D,c',hA₂,hD1,hc',hD⟩ := hD (η/4) (by linarith) (by linarith) c₁ K c (P+1) hc₁ hK hc
    (by linarith)
  obtain ⟨A,hA⟩ : ∃ A, A = max A₁ A₂ := ⟨_,rfl⟩
  have h₁ : A₁ ≤ A := by rw [hA]; exact le_max_left _ _
  have h₂ : A₂ ≤ A := by rw [hA]; exact le_max_right _ _
  have hA0 : 0 ≤ A := by linarith
  refine ⟨A,B,D,c',max H 2,hA₁.trans h₁,hB,hD1,hc',hH.trans (le_max_left _ _),?_⟩
  intro Ω _ μ _ N M hm t s hst y h hh hs hts
  have hhH : H ≤ h := (le_max_left _ _).trans hh
  have hh2 : 2 ≤ h := (le_max_right _ _).trans hh
  have hh0 : 0 < h := by linarith
  obtain ⟨R,hR,hC⟩ := hC h hhH
  obtain ⟨W,hW,hW',hC⟩ := hC Ω μ N M hm t s hst hs hts y
  have hp : s + R ≤ s + (2*h^P).toNNReal := add_le_add le_rfl (NNReal.le_toNNReal_of_coe_le hR)
  have hrt : s + R ≤ t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add]; linarith
  have hQ : ((s + R : Time):ℝ) - s ≤ h^(P+1) := by
    rw [NNReal.coe_add, Real.rpow_add hh0, Real.rpow_one]
    have : 0 < h^P := by positivity
    nlinarith
  refine ⟨W,hW,hW',fun i => ?_⟩
  obtain ⟨lev,u,z,F,S,hT,hSn,hSc,hSb⟩ := hC i
  obtain ⟨V,hVn,hVc,hVb⟩ := hD Ω μ N M hm t (s+R) s le_self_add hrt y i h (by linarith) hQ
    lev u z F hT
  have d₁ : budget A₁ h ≤ budget A h := budget_mono (by linarith) h₁ hh0.le
  have d₂ : ∀ l : ℕ, budget A₂ ((2:ℝ)^l) ≤ budget A ((2:ℝ)^l) := fun l =>
    budget_mono (by linarith) h₂ (by positivity)
  refine ⟨pad S _,fun l => pad (V l) _,pad_all .empty hSn,fun l => pad_all .empty (hVn l),?_,?_⟩
  · filter_upwards [hSc,hVc] with w g₁ g₂
    simp only [pad_union d₁, pad_union (d₂ _)]
    rw [← g₁, ← g₂]
    tauto
  intro G hG
  refine ⟨?_,fun l hl => ?_⟩
  · refine pad_all (p := fun E => FixedCount.charge μ (gate N M _ G ∩ E) _ 0 j ≤ _) ?_ fun q => ?_
    · rw [charge_empty]; exact bot_le
    · refine (hSb _ hp G hG j q).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        (charge_mono j (inter_subset_inter_right _ fun w hw => ?_) d₁))
      · have : 0 ≤ h^(1-η) := by positivity
        gcongr
      · have hw : |i - W w| ≤ ((budget A₁ h : ℕ) : ℤ) := hw
        exact hw.trans (by exact_mod_cast d₁)
  · refine pad_all (p := fun E => FixedCount.charge μ (gate N M _ G ∩ E) _ 0 j ≤ _) ?_ fun q => ?_
    · rw [charge_empty]; exact bot_le
    · refine (hVb _ hp G hG j l hl q).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        (charge_mono j (inter_subset_inter_right _ ?_) (d₂ l)))
      · gcongr
      · rintro w ⟨k,hk,hk'⟩
        exact ⟨k,hk,hk'.trans (by exact_mod_cast d₂ l)⟩

open Rate in
/-- F10 from the inputs of the slab lemma. -/
theorem fixedSiteRecovery {α : unitInterval} (hα : 0 < (α:ℝ)) {I : ℝ → ℝ}
    (hS : PriceSlopes.{u} α) (hL : LocalCover.{u} α) (hP : PowerSegment.{u} α)
    (hC : PowerConnection.{u} α) (hI : RateBasics.{u} α I)
    (hB : ∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) (hD : Doubling I)
    (hR : PowerReturn.{u} α I) : FixedSiteRecovery.{u} α :=
  site_recovery
    (siteChange α hα (siteSlab α hα (slabPath α hα hS hL hP) (slabRegion α hα hL) I hI
      (siteReturn α hα hC I hI hB hD hR)))
    (siteRedrawSupply α hα (rangeFromCover α hα hL))

end TetrominoDeposition.Cell
