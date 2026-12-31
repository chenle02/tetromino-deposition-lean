/-
Le Chen. Proof of L:mix-cuts: off a rare event half of the dyadic radii
are good at a given origin, and at a good radius the three path bounds hold. From the shells
(C8), the count of failed radii and the paths at a good radius (C9). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Near
public import TetrominoDeposition.Exchange.CutsOrigin
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Shells.Variables.Pairs

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Shells Exchange.Moments
open Shells.Variables (Band side span indices radius sampled)
open Cell (AxisZ Copies)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma budget_mono {A : ℝ → ℝ} {t₀ T u w h : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (huw : u ≤ w) (x y : ℤ) :
    0 ≤ costBudget A t₀ T u 0 h x y ∧
      costBudget A t₀ T u 0 h x y ≤ costBudget A t₀ T w 0 h x y := by
  have h1 : 0 ≤ Real.log (2 + T / max 1 h) := Real.log_nonneg (by
    have : 0 ≤ T / max 1 h := div_nonneg hT (by positivity)
    linarith)
  have h2 : 0 ≤ Real.log (2 + min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max T t₀) ^ 2) :=
    Real.log_nonneg (by
      have : 0 ≤ min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max T t₀) ^ 2 := by positivity
      linarith)
  unfold costBudget
  constructor <;> linarith

lemma span_nonneg (I : Band) : 0 ≤ span I := by
  unfold span radius
  positivity

/-- The bounds in a shell are weaker for a larger budget. -/
lemma bound_mono {A : ℝ → ℝ} {t₀ qs lam ε C G : ℝ} {k : ℕ} {I : Band} {u w : ℝ} {Y : AxisZ}
    (h : ShellBound X A t₀ qs lam ε C G k I u Y) (hA : ∀ s, t₀ ≤ s → 0 ≤ A s) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (hu : 0 ≤ u) (huw : u ≤ w) : ShellBound X A t₀ qs lam ε C G k I w Y := by
  have hb (h' : ℝ) (x y : ℤ) := budget_mono (A := A) (t₀ := t₀) (h := h') (span_nonneg I) hu huw x y
  have hp (h' : ℝ) (x y : ℤ) := pow_le_pow_left₀ (hb h' x y).1 (hb h' x y).2 k
  have hq (h' : ℝ) : 0 ≤ C * A (max h' t₀) := mul_nonneg hC (hA _ (le_max_right _ _))
  refine ⟨fun p hv hi => ?_,fun a b ha hb' hi x y => ?_,fun a b ha hb' hi x => ?_⟩
  · refine le_trans ?_ (h.lower p hv hi)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hp _ _ _) (hq _)) _
  · intro h' V hq' hV
    obtain ⟨p,hp1,hp2⟩ := h.upper a b ha hb' hi x y hq'
      ((mul_le_mul_of_nonneg_left (hp _ _ _) hC).trans hV)
    exact ⟨p,hp1,hp2.trans (by
      have := mul_le_mul_of_nonneg_left (hp h' x y) (hq h')
      linarith)⟩
  · obtain ⟨p,h1,h2,h3⟩ := h.stay a b ha hb' hi x
    exact ⟨p,h1,h2,h3.trans (mul_le_mul_of_nonneg_left (by linarith) hG)⟩

lemma film_law : filmLaw X =
    (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) :=
  (Measure.map_prod_map X.law X.law (Cell.stored_meas X.clocks) (Cell.stored_meas X.clocks)).symm

/-- Both fields are good at a radius where all shell variables are below the allowance. -/
lemma good_field {A : ℝ → ℝ} {t₀ qs lam ε C G κ Z : ℝ} {k j : ℕ}
    {U : Band → ℕ → Cell.RecordZ × Cell.RecordZ → ℝ} {z : Copies}
    (h : ShellsHold X A t₀ qs lam ε C G 1 k U z) (hA : ∀ s, t₀ ≤ s → 0 ≤ A s) (hC : 0 ≤ C)
    (hG : 0 ≤ G) (h0 : ∀ I, 0 ≤ U I j (ageRead X I z))
    (hj : ∀ I, U I j (ageRead X I z) ≤ shellAllowance κ Z (radius j) (span I)) :
    GoodField X A t₀ qs lam ε C G k κ Z (radius j) z.1 := by
  obtain ⟨h1,h2⟩ := h [] true
  exact ⟨h1,fun I => (h2 I).1,fun I =>
    bound_mono X ((h2 I).2 j (by simp)) hA hC hG (h0 I) (hj I)⟩

end OneDiagram

/-- The path bounds at the radius 2^j in the units of the clocks of X. -/
def NearRadius {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (L₁ L₂ L₃ M : ℝ) (j : ℕ)
    (Y : AxisZ) : Prop :=
  NearAt Y (rawSpeed X) (radius j / X.α) (A (radius j) ^ 2) (A (radius j) / X.d)
    L₁ L₂ L₃ (M / X.α) M

/-- **Good radii at one origin.** A measurable event F on the clocks has probability at most n^(-J)
if on F, seen from the origin (τ,x), fewer than half of the dyadic radii in [n^ξ, n^e] have the path
bounds. The constants L depend on J, and the size n₀ does not depend on the origin. -/
theorem near_origin.{v} (hS : UniformShell.{v}) (hN : UniformShellCount.{v})
    (hR : UniformGoodRadius.{v}) {ξ e P : ℝ} (hξ : 0 < ξ) (hξe : ξ < e) (heP : e ≤ P) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ A, ScaleFrom X t₀ A) ∧
      ∀ J : ℝ, 0 < J → ∃ L₁ L₂ L₃ n₀ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ ∧ 2 ≤ n₀ ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
          ∀ n : ℝ, n₀ ≤ n → ∀ (τ : ℝ) (x : ℤ) (F : Set AxisZ), MeasurableSet F →
            (∀ Y' ∈ F, RegularAxis Y' → ∀ Y, Rel (-τ) x Y' Y →
              Few (indices ξ e n) (((indices ξ e n).card+1)/2) fun j =>
                NearRadius X A L₁ L₂ L₃ (n ^ P) j Y) →
              filmLaw X F ≤ ENNReal.ofReal (n ^ (-J)) := by
  obtain ⟨t₀,G,ht₀,hG,hS⟩ := hS
  obtain ⟨ε,t₁,hε,hε',ht₁,hR⟩ := hR
  obtain ⟨k,r₀,hk,htr,hS⟩ := hS ε hε hε'
  obtain ⟨C,F₀,hC,hF₀,hS⟩ := hS (max r₀ t₁) (le_max_left _ _)
  obtain ⟨κ,hκ,hR⟩ := hR t₀ ε (max r₀ t₁) C G k ht₀ hε le_rfl (htr.trans (le_max_left _ _))
    (le_max_right _ _) hC hG hk ξ P hξ (hξe.trans_le heP)
  refine ⟨t₀,ht₀,fun S _ X => (hS S X).1,fun J hJ => ?_⟩
  obtain ⟨Z,n₁,hZ,hn₁,hN⟩ := (hN F₀ κ hF₀ hκ).1 ξ e (1/2) J hξ hξe (by norm_num) (by norm_num) hJ
  obtain ⟨M,g,hM,hR⟩ := hR κ Z 30 1 hκ le_rfl hZ (by norm_num) one_pos
  obtain ⟨δ₁,-,⟨m₁,-,b1⟩,-⟩ := hR 1 1 le_rfl le_rfl 1 one_pos
  set L₁ := M * (1 + 1 + 1) ^ g with hL₁
  have p1 : 0 ≤ L₁ := by positivity
  obtain ⟨δ₂,-,⟨m₂,-,b2⟩,-⟩ := hR (L₁+6) 1 (by linarith) le_rfl 1 one_pos
  set L₂ := M * (1 + (L₁+6) + 1) ^ g with hL₂
  have p2 : 0 ≤ L₂ := by positivity
  obtain ⟨δ₃,-,⟨m₃,-,b3⟩,-⟩ := hR (L₁+6) (L₂+1) (by linarith) (by linarith) 1 one_pos
  set L₃ := M * (1 + (L₁+6) + (L₂+1)) ^ g with hL₃
  have p3 : 0 ≤ L₃ := by positivity
  obtain ⟨T,hTm,hTr,hTl⟩ := axisShift.{v}
  refine ⟨L₁,L₂,L₃,max n₁ (max m₁ (max m₂ m₃)),p1,p2,p3,hn₁.trans (le_max_left _ _),?_⟩
  intro S _ X A hA n hn τ x F hF hX
  simp only [max_le_iff] at hn
  obtain ⟨hn1,hm1,hm2,hm3⟩ := hn
  have hn0 : 1 ≤ n := by linarith
  have hA0 (s : ℝ) (hs : t₀ ≤ s) : 0 ≤ A s := by linarith [(hA s hs).1]
  obtain ⟨⟨lam,hlam⟩,hU⟩ := (hS S X).2 A hA
  obtain ⟨U,hU,hold⟩ := hU lam hlam 1 le_rfl
  have hs := Cell.stored_meas X.clocks
  have hQ : IsProbabilityMeasure (X.law.map (Cell.stored X.N X.B)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving (Cell.stored X.N X.B) X.law (X.law.map (Cell.stored X.N X.B)) :=
    ⟨hs,rfl⟩
  have hff := hf.prod hf
  have hfm : MeasurePreserving (sampled (Cell.stored X.N X.B))
      ((X.law.prod X.law).prod (X.law.prod X.law)) (copiesLaw X) := hff.prod hff
  -- the variables of the shells on the four samples
  have hQ' : IsProbabilityMeasure (copiesLaw X) := by unfold copiesLaw; infer_instance
  let V (I : Band) (j : ℕ) (w : (S × S) × (S × S)) : ℝ :=
    U I j (ageRead X I (sampled (Cell.stored X.N X.B) w))
  have hVm (I : Band) (j : ℕ) : Measurable (V I j) :=
    (hU.measurable I j).comp ((hU.read I).comp hfm.measurable)
  have hVi : iIndepFun (fun I w j => V I j w) ((X.law.prod X.law).prod (X.law.prod X.law)) :=
    (Variables.indep_pull hfm (g := fun I z m => U I m (ageRead X I z)) fun I =>
      Measurable.of_eval fun m => (hU.measurable I m).comp (hU.read I)).mpr hU.independent
  have hVt (I : Band) (y : ℝ) (hy : 1 ≤ y) :
      ((X.law.prod X.law).prod (X.law.prod X.law)).real {w | ∃ j, y < V I j w} ≤
        F₀ * Real.exp (-y) := by
    have hm : MeasurableSet {z | ∃ m, y < U I m (ageRead X I z)} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun m =>
        measurableSet_lt measurable_const ((hU.measurable I m).comp (hU.read I))
    have h := hU.tail I y hy
    rw [measureReal_def,← hfm.measure_preimage hm.nullMeasurableSet] at h
    exact h
  have key := hN _ _ V hVm hVi hVt Z n le_rfl hn1
  obtain ⟨hTp,hTa⟩ := hTl X.α S X.law X.N X.B X.clocks (-τ) (-x)
  have hfst : MeasurePreserving
      (fun w : (S × S) × (S × S) => T (-τ) (-x) (sampled (Cell.stored X.N X.B) w).1)
      ((X.law.prod X.law).prod (X.law.prod X.law)) (filmLaw X) := by
    rw [film_law]
    exact hTp.comp (hff.comp measurePreserving_fst)
  rw [← hfst.measure_preimage hF.nullMeasurableSet]
  refine le_trans (measure_mono_ae ?_)
    ((ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal key))
  have r0 := Measure.quasiMeasurePreserving_fst (μ := X.law.prod X.law) (ν := X.law.prod X.law)
  have r1 := r0.ae
    ((AxisShift.quiet_pair X.clocks 0).mono fun _ k => k.1)
  have r2 := r0.ae hTa
  filter_upwards [hold,r1,r2] with w g1 g2 g3 g4
  rintro ⟨J₀,hJ₀,hc,hgood⟩
  have hreg : RegularAxis (sampled (Cell.stored X.N X.B) w).1 := g2
  have hrel : Rel (-τ) x (T (-τ) (-x) (sampled (Cell.stored X.N X.B) w).1)
      (sampled (Cell.stored X.N X.B) w).1 := by
    intro t m c
    have := g3 t (m+x) c
    rw [add_neg_cancel_right] at this
    exact this.symm
  have hfew := hX _ g4 (hTr _ _ _ hreg).1 _ hrel
  obtain ⟨K,hK⟩ : ∃ K : ℕ → Prop, ∀ j, K j ↔ j ∉ J₀ := ⟨_,fun _ => Iff.rfl⟩
  refine half_good (A := K) ?_ (few_mono (fun j hj hgj => ?_) hfew)
  · have hsub : ((indices ξ e n).filter fun j => ¬ K j) ⊆ J₀ := fun j hj =>
      not_not.mp fun h => (Finset.mem_filter.mp hj).2 ((hK j).mpr h)
    have hcard : (((indices ξ e n).filter fun j => ¬ K j).card : ℝ) ≤ J₀.card := by
      exact_mod_cast Finset.card_le_card hsub
    exact not_lt.mpr (hcard.trans hc)
  · obtain ⟨q1,q2⟩ := index_radius hn0 (by linarith) hj
    have q3 : radius j ≤ n ^ P := q2.trans (Real.rpow_le_rpow_of_exponent_le hn0 heP)
    have gf : GoodField X A t₀ (A (max r₀ t₁) ^ 2 / max r₀ t₁) lam ε C G k κ Z (radius j)
        (sampled (Cell.stored X.N X.B) w).1 :=
      good_field X g1 hA0 (by linarith) (by linarith)
        (fun I => zero_le_one.trans (hU.one_le I j _)) (hgood j hj ((hK j).mp hgj))
    exact ⟨⟨δ₁,(b1 S X A hA lam hlam _ n _ hm1 q1 q3 gf none).2.2⟩,
      ⟨δ₂,(b2 S X A hA lam hlam _ n _ hm2 q1 q3 gf none).2.1⟩,
      ⟨δ₃,(b3 S X A hA lam hlam _ n _ hm3 q1 q3 gf none).1⟩⟩

end TetrominoDeposition.Mix.NearCuts
