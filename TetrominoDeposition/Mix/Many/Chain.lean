/-
Le Chen. Proof of L:mix-many, seventh part: in one sample the regular
radii at which two paths fail form a chain of nested failures. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Many.Model
public import TetrominoDeposition.Mix.Many.Beside
public import TetrominoDeposition.Mix.CutOrigins
import TetrominoDeposition.Mix.Many.Fields
import TetrominoDeposition.Exchange.OptionsBadCut
import TetrominoDeposition.Exchange.OptionsVisible
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Variables (radius indices)

universe v

/-- At a distance d of the dyadic indices both the radii and the scales differ by the factor K. -/
lemma far_apart {a b R t₀ : ℝ} (hR : PowerRatioWith.{v} a b R t₀) (K : ℝ) : ∃ d : ℕ, 0 < d ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
      ∀ j' j : ℕ, t₀ ≤ radius j' → j' + d ≤ j →
        K * radius j' ≤ radius j ∧ K * A (radius j') ≤ A (radius j) := by
  obtain ⟨ha,-,-,hR1,ht,hR⟩ := hR
  have h2 : Tendsto (fun d : ℕ => (2:ℝ)^d) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨d,h3,h4,hd⟩ := ((h2.eventually_ge_atTop K).and
    ((((tendsto_rpow_atTop ha).comp h2).eventually_ge_atTop (K*R)).and
      (eventually_gt_atTop 0))).exists
  refine ⟨d,hd,fun S _ X A hA j' j h0 hj => ?_⟩
  have hr' : 0 < radius j' := (by unfold radius; positivity)
  have h5 : (2:ℝ)^d * radius j' ≤ radius j := by
    unfold radius
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h6 : radius j' ≤ radius j := by
    unfold radius
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hA' := hA _ h0
  have hA0 : 0 < A (radius j') := zero_lt_one.trans_le hA'.1
  have h7 := (hR S X _ _ _ _ h0 h6 hA' (hA _ (h0.trans h6))).1
  refine ⟨(mul_le_mul_of_nonneg_right h3 hr'.le).trans h5,?_⟩
  have h8 : K*R ≤ (radius j/radius j')^a := h4.trans
    (Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hr').mpr h5) ha.le)
  have h9 : K ≤ (radius j/radius j')^a/R := (le_div_iff₀ (by linarith)).mpr h8
  exact (le_div_iff₀ hA0).mp (h9.trans h7)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The mesh point of the cut o at the sticky radius r. -/
def meshPoint (A : ℝ → ℝ) (r : ℝ) (o : Cut) : ℤ × ℤ :=
  (round ((⌊X.α * o.1⌋ : ℝ) / (r / 8)),round ((o.2 : ℝ) / (⌈A r ^ 2⌉ : ℝ)))

lemma point_time (A : ℝ → ℝ) (r : ℝ) (o : Cut) :
    gridTime (r/X.α) (meshPoint X A r o) = meshTime X r o := by
  unfold gridTime meshPoint meshTime
  ring

lemma point_site (A : ℝ → ℝ) (r : ℝ) (o : Cut) :
    meshPlace (A r^2) (meshPoint X A r o) = meshSite (A r^2) o := rfl

lemma mesh_close {r : ℝ} (hr : 16 ≤ r) (o : Cut) : |meshTime X r o - o.1| ≤ r/X.α/8 := by
  have ha := X.pos
  have h1 := abs_sub_round ((⌊X.α * o.1⌋ : ℝ) / (r / 8))
  have e : meshTime X r o - (⌊X.α * o.1⌋ : ℝ)/X.α =
      -((⌊X.α * o.1⌋ : ℝ) / (r / 8) - round ((⌊X.α * o.1⌋ : ℝ) / (r / 8))) * (r/8/X.α) := by
    unfold meshTime
    field_simp
    ring
  have h2 : |meshTime X r o - (⌊X.α * o.1⌋ : ℝ)/X.α| ≤ 1/2*(r/8/X.α) := by
    rw [e,abs_mul,abs_neg,abs_of_pos (div_pos (by linarith : 0 < r/8) ha)]
    exact mul_le_mul_of_nonneg_right h1 (div_pos (by linarith : 0 < r/8) ha).le
  obtain ⟨h3,h4⟩ := cutOrigin_near X o
  change (⌊X.α * o.1⌋ : ℝ)/X.α ≤ o.1 at h3
  change o.1 - (⌊X.α * o.1⌋ : ℝ)/X.α ≤ 1/X.α at h4
  have h5 : 1/(X.α:ℝ) ≤ 1/2*(r/8/X.α) := by
    rw [show 1/2*(r/8/(X.α:ℝ)) = r/16/X.α by ring]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  have e2 : r/(X.α:ℝ)/8 = 1/2*(r/8/X.α) + 1/2*(r/8/X.α) := by ring
  obtain ⟨h6,h7⟩ := abs_le.mp h2
  rw [e2]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The field Y with the clocks of Z in the cylinder of the mesh point a. -/
def refill (A : ℝ → ℝ) (D : ℝ) (j : ℕ) (a : ℤ × ℤ) (Y Z : AxisZ) : AxisZ :=
  fillBox ((tubes X A D).lo j a) ((tubes X A D).hi j a) ((tubes X A D).sites j a) Y Z

/-- What is asked of a field at one mesh point: no launch at the four times of `CutRejoin`. -/
structure Quiet (N : ℝ) (l : Ordered.Offers) (s u : ℝ) (Y : AxisZ) : Prop where
  regular : RegularAxis Y
  search : FiniteSearch Y
  reached : Count.Reached N Y (rewards l)
  still : ∀ T ∈ ({u-15*s,u-6*s,u+6*s,u+9*s} : Set ℝ), ∀ k, ¬ Launch Y T k

/-- Y is quiet, and so are almost all its refilled fields. They agree with Y off the cylinder and
pass the test of the count exactly if the new clocks do. -/
def Ready (A : ℝ → ℝ) (D N : ℝ) (l : Ordered.Offers) (G : ℝ → Count.Centre → Set AxisZ)
    (J : Finset ℕ) (Y : AxisZ) : Prop :=
  ∀ j ∈ J, ∀ a : ℤ × ℤ, let s := radius j/X.α
    Quiet N l s (gridTime s a) Y ∧ ∀ᵐ w ∂X.law.prod X.law,
      Quiet N l s (gridTime s a) (refill X A D j a Y (film X w)) ∧
      AgreeOff ((tubes X A D).lo j a) ((tubes X A D).hi j a) ((tubes X A D).sites j a) Y
        (refill X A D j a Y (film X w)) ∧
      (refill X A D j a Y (film X w) ∈ G (radius j) (countAt s (A (radius j)^2) a) ↔
        film X w ∈ G (radius j) (countAt s (A (radius j)^2) a))

/-- The new clocks put Y in E with probability at least 1/2. -/
lemma half_new {A : ℝ → ℝ} {D : ℝ} {j : ℕ} {a : ℤ × ℤ} {E : Set AxisZ} (hE : MeasurableSet E)
    {Y : AxisZ} (h : (X.law.prod X.law).real {w | refill X A D j a Y (film X w) ∉ E} ≤ 1/2) :
    Y ∈ (tubes X A D).half (filmLaw X) j a E := by
  have := X.prob
  have hf : Measurable (film X) := (Cell.stored_meas X.clocks).prodMap (Cell.stored_meas X.clocks)
  have hg : Measurable fun Z => refill X A D j a Y Z :=
    (fillBox_meas _ _ _).comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableSet {w | refill X A D j a Y (film X w) ∈ E} := (hg.comp hf) hE
  have e : average (filmLaw X) ((tubes X A D).lo j a) ((tubes X A D).hi j a)
      ((tubes X A D).sites j a) (E.indicator 1) Y =
        (X.law.prod X.law) {w | refill X A D j a Y (film X w) ∈ E} := by
    rw [← lintegral_indicator_one hm]
    exact lintegral_map ((measurable_one.indicator hE).comp hg) hf
  change 2⁻¹ ≤ average _ _ _ _ _ _
  rw [e,← ofReal_measureReal]
  have h1 : (X.law.prod X.law).real {w | refill X A D j a Y (film X w) ∉ E} =
      1 - (X.law.prod X.law).real {w | refill X A D j a Y (film X w) ∈ E} :=
    probReal_compl_eq_one_sub hm
  rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The refill and the test fail with probability at most 1/10 each. -/
lemma both_new {G : Set AxisZ} (hG : MeasurableSet G) (h : 1-1/10 ≤ (filmLaw X).real G)
    {A B : S × S → Prop} (hA : (X.law.prod X.law).real {w | ¬ A w} ≤ 1/10)
    (hB : ∀ᵐ w ∂X.law.prod X.law, A w → film X w ∈ G → B w) :
    (X.law.prod X.law).real {w | ¬ B w} ≤ 1/2 := by
  have := X.prob
  have hf : Measurable (film X) := (Cell.stored_meas X.clocks).prodMap (Cell.stored_meas X.clocks)
  have h1 : (X.law.prod X.law).real {w | film X w ∉ G} ≤ 1/10 := by
    have e : (X.law.prod X.law).real {w | film X w ∈ G} = (filmLaw X).real G :=
      (map_measureReal_apply hf hG).symm
    have e2 : (X.law.prod X.law).real {w | film X w ∉ G} =
      1 - (X.law.prod X.law).real {w | film X w ∈ G} := probReal_compl_eq_one_sub (hf hG)
    linarith
  calc (X.law.prod X.law).real {w | ¬ B w}
      ≤ (X.law.prod X.law).real ({w | ¬ A w} ∪ {w | film X w ∉ G}) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hB] with w hw hn
        by_contra hc
        rw [mem_union,not_or] at hc
        exact hn (hw (not_not.mp hc.1) (not_not.mp hc.2))
    _ ≤ 1/10 + 1/10 := (measureReal_union_le _ _).trans (add_le_add hA h1)
    _ ≤ 1/2 := by norm_num

/-- What the sizes have to satisfy at the indices J, and at two of them at distance d. -/
structure Sizes (A : ℝ → ℝ) (C D δ ξ e N t : ℝ) (d : ℕ) (J : Finset ℕ) : Prop where
  large : ∀ j ∈ J, 16 ≤ radius j ∧ 1 ≤ A (radius j) ∧ e ≤ A (radius j)/X.d
  six : ∀ j ∈ J, A (radius j) ≤ A (6*radius j) ∧ A (6*radius j)^2 ≤ 6*A (radius j)^2
  room : ∀ j ∈ J, 60*(radius j/X.α) ≤ t ∧ t + 60*(radius j/X.α) ≤ N
  far : ∀ j' ∈ J, ∀ j ∈ J, j' + d ≤ j → 1000*radius j' ≤ radius j ∧ 24*radius j' ≤ δ*radius j ∧
    (C+2)*A (radius j')^2 ≤ A (radius j)^2 ∧ C*A (radius j') ≤ ξ*A (radius j)

end OneDiagram

/-- **The chain of one sample.** At the cut (t, z) the radii of R are regular for the witnesses o,
and two paths fail at each of them. The events I and T are those of `uniform_model`. -/
theorem chain_of_fails (hrej : CutRejoin.{v}) {S : Type v} [MeasurableSpace S] (X : Diagram S)
    {A : ℝ → ℝ} {D₀ B B' δ ξ s e N : ℝ} {d : ℕ} {J R : Finset ℕ} {o : Cut} {l : Ordered.Offers}
    {G : ℝ → Count.Centre → Set AxisZ} {centres : ℕ → Finset (ℤ × ℤ)}
    {I T : ℕ → ℤ × ℤ → Set AxisZ} {Y : AxisZ} {p : Bool → History} (hD₀ : 1 ≤ D₀) (hB : 1 ≤ B)
    (hB' : 1 ≤ B') (hs : 0 < s) (hξ1 : ξ ≤ 1)
    (hsz : Sizes X A (20*(1+B+B')) (cylinderRadius D₀ B) δ ξ e N o.1 d J)
    (hG : ∀ j ∈ J, Count.Tests (filmLaw X) (6*(radius j/X.α)) (A (6*radius j)^2) (1/10) (G (radius j)))
    (hc : ∀ j ∈ J, meshPoint X A (radius j) o ∈ centres j)
    (hm : ∀ j a, MeasurableSet (I j a) ∧ MeasurableSet (T j a))
    (hIT : ∀ j ∈ J, ∀ a ∈ centres j, let r := radius j; let s' := r/X.α
      (∀ Y, RegularAxis Y → (Y ∈ I j a ↔ Y ∈ G r (countAt s' (A r^2) a) ∧
        Count.Evidence (rawSpeed X) N (6*s') (A (6*r)/X.d) (A (6*r)^2) (20*(1+B+B'))
          (countAt s' (A r^2) a) Y (rewards l))) ∧
      ∀ Y, RegularAxis Y → FiniteSearch Y → ∀ i : Bool, ∃ g : ℤ → ℤ → WithBot ℝ,
        PricesAt N (gridTime s' a - 6*s') (12*s') Y (rewards l) i g ∧
        (PriceFail (gridTime s' a - 6*s') (12*s') (meshPlace (A r^2) a)
          (cylinderRadius D₀ B*A r^2) ((cylinderRadius D₀ B-1)*A r^2) (2*ξ*(A r/X.d))
          (s/20*A r^2) (1/100*s') (pairPrice g) Y → Y ∈ T j a))
    (hY : Ready X A (cylinderRadius D₀ B) N l G J Y)
    (hp : CutPair N o.1 e o.2 Y (rewards l) p) (hR : R ⊆ J)
    (hreg : ∀ j ∈ R, RegularAt X N A D₀ B B' (s/40) δ (radius j) l o Y p)
    (hfail : ∀ j ∈ R, FailsNear N (radius j/X.α) (A (radius j)^2) (A (radius j)/X.d) D₀ ξ s o.1 o.2
      (rewards l) Y) :
    Nest X A (cylinderRadius D₀ B) d centres I T R Y := by
  have ha := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.mpr ha
  set D := cylinderRadius D₀ B
  have hD : 30 ≤ D := le_max_left _ _
  set C := 20*(1+B+B')
  have hC : 60 ≤ C := by simp only [C]; linarith
  -- the sizes at one radius
  have base : ∀ j ∈ R, 0 < radius j/X.α ∧ 1 ≤ A (radius j)^2 ∧ 0 < A (radius j)/X.d ∧
      |meshTime X (radius j) o - o.1| ≤ radius j/X.α/8 ∧
      |(meshSite (A (radius j)^2) o:ℝ) - o.2| ≤ A (radius j)^2 ∧
      0 ≤ meshTime X (radius j) o - 51*(radius j/X.α) ∧
      meshTime X (radius j) o + 45*(radius j/X.α) ≤ N := by
    intro j hj
    obtain ⟨h1,h2,-⟩ := hsz.large j (hR hj)
    obtain ⟨h3,h4⟩ := hsz.room j (hR hj)
    have h0 : 0 < radius j/X.α := div_pos (by linarith) ha
    have h5 := mesh_close X h1 o
    obtain ⟨h6,h7⟩ := abs_le.mp h5
    exact ⟨h0,one_le_pow₀ h2,div_pos (by linarith) hd,h5,meshSite_near (one_le_pow₀ h2) o,
      by linarith,by linarith⟩
  -- the count sees the witnesses after new clocks, and every old path keeps either side
  have seen : ∀ j ∈ R, ∀ᵐ w ∂X.law.prod X.law,
      Refilled (rawSpeed X) (radius j/X.α) (A (radius j)^2) (A (radius j)/X.d) D B'
        (meshTime X (radius j) o) (meshSite (A (radius j)^2) o) p
        (refill X A D j (meshPoint X A (radius j) o) Y (film X w)) →
      film X w ∈ G (radius j) (countAt (radius j/X.α) (A (radius j)^2)
        (meshPoint X A (radius j) o)) →
      let Y' := refill X A D j (meshPoint X A (radius j) o) Y (film X w)
      RegularAxis Y' ∧ FiniteSearch Y' ∧ Y' ∈ I j (meshPoint X A (radius j) o) ∧
        ∀ i h q, Contender (Count.whole N Y) (Count.price (rewards l) i) h q →
          KeepsSide N (radius j/X.α) (A (radius j)^2) (A (radius j)/X.d) D C
            (meshTime X (radius j) o) (meshSite (A (radius j)^2) o) (rewards l) p Y' i h q := by
    intro j hj
    obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := base j hj
    obtain ⟨h1,h2,h3⟩ := hsz.large j (hR hj)
    obtain ⟨h4,h5⟩ := hsz.six j (hR hj)
    obtain ⟨hq,hall⟩ := hY j (hR hj) (meshPoint X A (radius j) o)
    filter_upwards [hall] with w ⟨hq',hag,hloc⟩ hf hg
    rw [point_time] at hq hq'
    have key := hrej (S × S) (X.law.prod X.law) (film X) (rawSpeed X) N (radius j/X.α)
      (A (radius j)^2) (A (radius j)/X.d) (A (6*radius j)^2) (A (6*radius j)/X.d) D₀ B B' (s/40) δ
      o.1 (meshTime X (radius j) o) e o.2 (meshSite (A (radius j)^2) o) Y _ (rewards l) p b1 b2 b3
      (pow_le_pow_left₀ (by linarith) h4 2) h5 (div_le_div_of_nonneg_right h4 hd.le) hD₀ hB hB' b4
      b5 b6 b7 hq.regular hq'.regular hq.reached hq'.reached h3 hp (hreg j hj)
      (by
        have h := hag
        unfold tubes at h
        simp only [point_time,point_site] at h
        exact h) hf
      fun T hT k => ⟨hq.still T hT k,hq'.still T hT k⟩
    refine ⟨hq'.regular,hq'.search,((hIT j (hR hj) _ (hc j (hR hj))).1 _ hq'.regular).mpr
      ⟨hloc.mpr hg,?_⟩,key.2⟩
    have := key.1
    unfold countAt
    rw [point_time,point_site]
    exact this
  have fresh : ∀ j ∈ R, (X.law.prod X.law).real {w | ¬ Refilled (rawSpeed X) (radius j/X.α)
      (A (radius j)^2) (A (radius j)/X.d) D B' (meshTime X (radius j) o)
      (meshSite (A (radius j)^2) o) p
      (refill X A D j (meshPoint X A (radius j) o) Y (film X w))} ≤ 1/10 := by
    intro j hj
    have h := (hreg j hj).fresh
    unfold refill tubes
    simp only [point_time,point_site]
    exact h
  have test := fun j hj => hG j (hR hj) (countAt (radius j/X.α) (A (radius j)^2)
    (meshPoint X A (radius j) o))
  refine ⟨fun j => meshPoint X A (radius j) o,fun j hj => ⟨hc j (hR hj),?_,
    fun j' hj' hjj => ⟨?_,?_⟩⟩⟩
  · refine half_new X (hm _ _).1 (both_new X (test j hj).1 (test j hj).2.2 (fresh j hj) ?_)
    filter_upwards [seen j hj] with w hw h1 h2
    exact (hw h1 h2).2.2.1
  · obtain ⟨b1,b2,-,b4,b5,-⟩ := base j hj
    obtain ⟨c1,c2,-,c4,c5,-⟩ := base j' hj'
    obtain ⟨f1,-,f3,-⟩ := hsz.far j' (hR hj') j (hR hj) hjj
    have f1' : 1000*(radius j'/X.α) ≤ radius j/X.α := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right f1 ha.le
    obtain ⟨b8,b9⟩ := abs_le.mp b4
    obtain ⟨c8,c9⟩ := abs_le.mp c4
    unfold Boxes.In tubes
    simp only [point_time,point_site]
    refine ⟨by linarith,by linarith,fun i hi => ?_⟩
    change |(i:ℝ) - meshSite (A (radius j')^2) o| ≤ D*A (radius j')^2 at hi
    change |(i:ℝ) - meshSite (A (radius j)^2) o| ≤ D*A (radius j)^2
    have g1 := abs_sub_le (i:ℝ) (meshSite (A (radius j')^2) o) (meshSite (A (radius j)^2) o)
    have g2 := abs_sub_le (meshSite (A (radius j')^2) o:ℝ) o.2 (meshSite (A (radius j)^2) o)
    rw [abs_sub_comm (o.2:ℝ)] at g2
    have g3 : 3*A (radius j')^2 ≤ A (radius j)^2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans f3
    nlinarith
  · obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := base j hj
    obtain ⟨c1,c2,-,c4,c5,-⟩ := base j' hj'
    obtain ⟨f1,f2,f3,f4⟩ := hsz.far j' (hR hj') j (hR hj) hjj
    refine half_new X ((hm _ _).1.inter (hm _ _).2) (both_new X (test j' hj').1 (test j' hj').2.2
      (fresh j' hj') ?_)
    filter_upwards [seen j' hj'] with w hw h1 h2
    obtain ⟨k1,k2,k3,k4⟩ := hw h1 h2
    refine ⟨k3,?_⟩
    have g1 : 1000*(radius j'/X.α) ≤ radius j/X.α := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right f1 ha.le
    have g2 : 24*(radius j'/X.α) ≤ δ*(radius j/X.α) := by
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right f2 ha.le
    have g4 : C*(A (radius j')/X.d) ≤ ξ*(A (radius j)/X.d) := by
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right f4 hd.le
    obtain ⟨i,hi⟩ := fail_seen c1 c2 b3 hD₀ hs hξ1 (by linarith) b4 c4 b5 c5 g1 g2 f3 g4
      (by linarith) (by linarith) (cuttingPlanarity _ k1).1 k2 (hreg j hj) k4
      (fun i => Visible.path (hp.slack i)) (hfail j hj)
    obtain ⟨g,hg,hg'⟩ := (hIT j (hR hj) _ (hc j (hR hj))).2 _ k1 k2 i
    refine hg' ?_
    rw [point_time] at hg ⊢
    rw [point_site,show 1/100*(radius j/(X.α:ℝ)) = radius j/X.α/100 by ring]
    exact hi g hg

end TetrominoDeposition.Mix.Many
