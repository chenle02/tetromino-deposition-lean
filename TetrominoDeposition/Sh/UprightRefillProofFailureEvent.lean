/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Partition by the finite set of offered pairs
before inserting the exterior price. Adapted from Exchange.OptionsFailPrices. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofPiece
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.FailPrices

lemma change_price {a t y W w b : ℝ} {X : AxisZ} {p : History}
    {f f' : Price} (he : ∀ q : History, Interior.Confined a t y W X q →
      ∀ u, f q.start q.finish u ↔ f' q.start q.finish u)
    (hp : Kept a t y W w b f X p) : Kept a t y W w b f' X p := by
  have hs (q : History) (hq : Interior.Confined a t y W X q) (x : ℝ) :
      scored f q x ↔ scored f' q x := by simp only [scored,he q hq]
  have ha : {x | ∃ q, Runs (Interior.Confined a t y W X) f q x} =
      {x | ∃ q, Runs (Interior.Confined a t y W X) f' q x} := by
    ext x
    exact exists_congr fun q => and_congr_right fun hq => hs q hq x
  obtain ⟨h,⟨s,M,hsc,hm,hb⟩,hc⟩ := hp
  exact ⟨h,⟨s,M,(hs _ h _).mp hsc,ha ▸ hm,hb⟩,hc⟩

def Covers {m : ℕ} (μ : Measure AxisZ) (a t y W w b h l τ : ℝ) (ends : Fin m → ℤ × ℤ) : Prop :=
  ∃ A : Set ((Fin m → ℝ) × AxisZ), MeasurableSet A ∧
    (∀ X, RegularAxis X → ∀ r, Cylinder.Fail a t y W w b h l ends r X → (r,X) ∈ A) ∧
    (∀ r, (Diameter.Region.mk a (a+t) (siteWindow y W)).Local (fun X => (r,X) ∈ A)) ∧
    ∀ r, μ.real {X | (r,X) ∈ A} ≤ τ

theorem fail_given {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (h : MarkedClocks α P N B)
    {a t y W w b d l τ : ℝ} (ht : 0 ≤ t) (f : AxisZ → ℤ → ℤ → WithBot ℝ)
    (hf : ∀ i ∈ siteWindow y W, ∀ k ∈ siteWindow y W,
      (∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k}) ∧
      OffBox a (a+t) (siteWindow y W) fun X => f X i k) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    (∀ (m : ℕ) (ends : Fin m → ℤ × ℤ), Covers μ a t y W w b d l τ ends) →
    ∃ T : Set AxisZ, MeasurableSet T ∧
      (∀ X, RegularAxis X → Bad a t y W w b d l (pairPrice (f X)) X → X ∈ T) ∧
      ∀ g : AxisZ → ℝ≥0∞, Measurable g → Blind μ a (a+t) (siteWindow y W) g →
        ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
  classical
  intro Q μ hc
  have := Cell.stored_prob h
  have hab : a ≤ a+t := by linarith
  let J : Finset ℤ := (Diameter.site_finite y W).toFinset
  have hJ : ∀ i, i ∈ J ↔ i ∈ siteWindow y W := fun i => (Diameter.site_finite y W).mem_toFinset
  have hfm : ∀ i ∈ J, ∀ k ∈ J, ∀ c : ℝ, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k} :=
    fun i hi k hk => (hf i ((hJ i).mp hi) k ((hJ k).mp hk)).1
  have hfo : ∀ i ∈ J, ∀ k ∈ J, OffBox a (a+t) (siteWindow y W) fun X => f X i k :=
    fun i hi k hk => (hf i ((hJ i).mp hi) k ((hJ k).mp hk)).2
  choose A hA hfail hloc hb using fun s : Finset (ℤ × ℤ) => hc s.card (ends s)
  let V := (J ×ˢ J).powerset
  let T := ⋃ s ∈ V, {X | offered J f X = s} ∩ {X | (vector f s X,X) ∈ A s}
  have hsub : ∀ s ∈ V, ∀ j, (ends s j).1 ∈ J ∧ (ends s j).2 ∈ J := fun s hs j =>
    Finset.mem_product.mp (Finset.mem_powerset.mp hs (s.equivFin.symm j).2)
  have hv : ∀ s ∈ V, Measurable (vector f s) := fun s hs => Measurable.of_eval fun j =>
    unbot_meas (hfm _ (hsub s hs j).1 _ (hsub s hs j).2)
  have hvo : ∀ s ∈ V, OffBox a (a+t) (siteWindow y W) (vector f s) := fun s hs X Y hX hY he => by
    funext j
    exact congrArg (WithBot.unbotD 0) (hfo _ (hsub s hs j).1 _ (hsub s hs j).2 X Y hX hY he)
  have hoo : OffBox a (a+t) (siteWindow y W) (offered J f) := fun X Y hX hY he => by
    unfold offered
    refine Finset.filter_congr fun i hi => ?_
    have := hfo _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2 X Y hX hY he
    simp only at this
    rw [this]
  have hvm : ∀ X, offered J f X ∈ V := fun X => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine ⟨T,?_,fun X hX hF => ?_,fun g hg hgo => ?_⟩
  · exact Finset.measurableSet_biUnion _ fun s hs => (offered_meas hfm s).inter
      (((hv s hs).prodMk measurable_id) (hA s))
  · have hP : ∀ p, Interior.Confined a t y W X p → ∀ u, pairPrice (f X) p.start p.finish u ↔
        Pairs (ends (offered J f X)) (vector f (offered J f X) X) p.start p.finish u :=
      fun p hp u => vector_iff ((hJ _).mpr (ends_mem hX hp).1) ((hJ _).mpr (ends_mem hX hp).2) u
    obtain ⟨p,q,hp,hq,hn⟩ := hF
    exact mem_iUnion₂.mpr ⟨_,hvm X,rfl,hfail _ X hX _
      ⟨p,q,change_price hP hp,change_price hP hq,hn⟩⟩
  · let G := fun (s : Finset (ℤ × ℤ)) X => if offered J f X = s then g X else 0
    have hGm : ∀ s, Measurable (G s) := fun s =>
      Measurable.ite (offered_meas hfm s) hg measurable_const
    have hGo : ∀ s, Blind μ a (a+t) (siteWindow y W) (G s) := fun s => by
      have h1 : Blind μ a (a+t) (siteWindow y W) fun X => if offered J f X = s then 1 else 0 :=
        blind h hab (Measurable.ite (offered_meas hfm s) measurable_const measurable_const)
          fun X Y hX hY he => by simp only [hoo X Y hX hY he]
      have hG1 : ∀ X, G s X = (if offered J f X = s then 1 else 0) * g X := fun X => by
        simp only [G]; split_ifs <;> simp
      filter_upwards [hgo,h1] with w hw hw1
      rw [hG1,hG1,hw,hw1]
    have hsum : ∀ X, ∑ s ∈ V, G s X = g X := fun X => by
      simp only [G]
      rw [Finset.sum_ite_eq,ite_eq_left (hvm X)]
    have hle : ∀ X, g X * T.indicator 1 X ≤
        ∑ s ∈ V, G s X * (A s).indicator 1 (vector f s X,X) := by
      intro X
      by_cases hX : X ∈ T
      · obtain ⟨s,hs,h1,h2⟩ := mem_iUnion₂.mp hX
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) hs)
        have h1' : offered J f X = s := h1
        have h2' : (vector f s X,X) ∈ A s := h2
        simp [G,h1',h2',hX]
      · simp [hX]
    calc ∫⁻ X, g X * T.indicator 1 X ∂μ
        ≤ ∫⁻ X, ∑ s ∈ V, G s X * (A s).indicator 1 (vector f s X,X) ∂μ := lintegral_mono hle
      _ = ∑ s ∈ V, ∫⁻ X, G s X * (A s).indicator 1 (vector f s X,X) ∂μ :=
          lintegral_finsetSum _ fun s hs => (hGm s).mul
            ((measurable_one.indicator (hA s)).comp ((hv s hs).prodMk measurable_id))
      _ ≤ ∑ s ∈ V, ENNReal.ofReal τ * ∫⁻ X, G s X ∂μ := Finset.sum_le_sum fun s hs =>
          plug h hab (hA s) (hloc s) (hv s hs) (hvo s hs) (hGm s) (hGo s) fun r => by
            rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hb s r)
      _ = ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
          rw [← Finset.mul_sum,← lintegral_finsetSum _ fun s _ => hGm s]
          simp only [hsum]

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
