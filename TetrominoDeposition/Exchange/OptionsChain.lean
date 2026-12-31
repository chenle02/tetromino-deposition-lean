/-
Le Chen. The join J5c: failures at regular radii of one cut give the chain of J4. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsChainTarget
import TetrominoDeposition.Exchange.OptionsPass
import TetrominoDeposition.Exchange.OptionsVisible
import TetrominoDeposition.Exchange.OptionsRegular
import TetrominoDeposition.Exchange.OptionsModelCount
import TetrominoDeposition.Exchange.OptionsRecentre
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Shells.Interior.SepWidth
import TetrominoDeposition.Shells.CuttingPlanarity.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Copies)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Count
open Shells.Variables

namespace JoinChain

lemma seen_move {s t : ℝ} {x y : ℤ} {X₁ Y₀ Y : AxisZ} (h₀ : SeenFrom t x Y₀ Y)
    (h₁ : SeenFrom s y X₁ Y) : SeenFrom (s-t) (y-x) X₁ Y₀ := by
  intro a i e
  have k := h₀ (a+(s-t)) (i+(y-x)) e
  rw [show a+(s-t)+t = a+s by ring,show i+(y-x)+x = i+y by ring] at k
  exact k.symm.trans (h₁ a i e)

/-- The witnesses in the window about the rounded cut. -/
lemma window {S : Scales} {v K₀ Λ δ η M N h r t t₁ : ℝ} {x : ℤ} {l : Ordered.Offers} {X : AxisZ}
    {p : Bool → History} (hr : 0 < r) (hW : 1 ≤ S.W r) (hK₀ : 1 ≤ K₀) (hB : h ≤ S.B r)
    (hin : Within l N M r t x) (h1 : |t₁-t| ≤ r/16) (hlong : Long S v K₀ Λ δ η M r t x X)
    (hp : Witnesses l N h t₁ x X p) (j : Bool) (c : Layer) (hc : (p j).On none c)
    (ht : |time c - t| ≤ 52*r) : |((p j).site c:ℝ) - x| ≤ Λ*S.W r := by
  obtain ⟨X₀,hs0,hl0⟩ := hlong
  have h1' := abs_le.mp h1
  have hlo := hin.low
  have hhi := hin.high
  have hP : whole N X (p j) := by
    obtain ⟨d,⟨m,s,_,hs,_⟩,_⟩ := hp.near j
    exact hs.1
  have hon : (p j).On none (before t₁) := by
    refine ⟨.inl rfl,?_,?_⟩
    · rw [hP.2.1]
      exact Prod.Lex.toLex_mono ⟨by linarith,le_rfl⟩
    · rw [hP.2.2]
      exact Prod.Lex.toLex_mono ⟨by linarith,show (0 : Fin 3) ≤ 2 by decide⟩
  refine wideWindowSupply X X₀ v N r (S.W r) (S.B r) 52 K₀ Λ δ η M t h x l hs0 hr
    (by norm_num) (by linarith) (by linarith) (by linarith) hB hin.horizon hin.offers hin.single
    hl0 j (p j) (hp.near j) ⟨before t₁,hon,?_,?_⟩ c hc ht
  · change |t₁ - t| ≤ _
    linarith
  · have hk : 1 ≤ K₀*S.W r := by nlinarith
    cases j
    · rw [hp.one]; push_cast; rw [add_sub_cancel_left,abs_one]; exact hk
    · rw [hp.list,sub_self,abs_zero]; linarith

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- If the filling misses E with probability at most 1/2, then Y is in the set `half`. -/
lemma half_of (hρ : MarkedClocks α ρ frames flags) {S : Scales} {D : ℝ} {j : ℕ} {a : ℤ × ℤ}
    {E : Set AxisZ} (hE : MeasurableSet E) {Y : AxisZ}
    (h : (ρ.prod ρ) {y | renew S D j a Y (axis y) ∉ E} ≤ 2⁻¹) :
    Y ∈ (cylinders S D).half ((ρ.map half).prod (ρ.map half)) j a E := by
  have : IsProbabilityMeasure (ρ.map half) := stored_probability hρ
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have ha : MeasurePreserving axis (ρ.prod ρ) ((ρ.map half).prod (ρ.map half)) := hh.prod hh
  have hf : Measurable fun y => renew S D j a Y y :=
    (fillBox_meas _ _ _).comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableSet {y | renew S D j a Y (axis y) ∈ E} := (hf.comp ha.measurable) hE
  have e : average ((ρ.map half).prod (ρ.map half)) ((cylinders S D).lo j a)
      ((cylinders S D).hi j a) ((cylinders S D).sites j a) (E.indicator 1) Y =
        (ρ.prod ρ) {y | renew S D j a Y (axis y) ∈ E} := by
    rw [← lintegral_indicator_one hm]
    exact (ha.lintegral_comp ((measurable_one.indicator hE).comp hf)).symm
  change 2⁻¹ ≤ average _ _ _ _ _ _
  rw [e]
  have h1 := prob_add_prob_compl (μ := ρ.prod ρ) hm
  by_contra hc
  have h2 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h) (not_le.mp hc) h
  rw [ENNReal.inv_two_add_inv_two] at h2
  exact h2.ne h1

/-- The estimates and the test fail with probability at most 1/10 each. -/
lemma two_tests (hρ : MarkedClocks α ρ frames flags) {G : Set AxisZ} (hG : MeasurableSet G)
    (h : 1-1/10 ≤ ((ρ.map half).prod (ρ.map half)).real G) {A : Film × Film → Prop}
    (hA : (ρ.prod ρ) {y | ¬ A y} ≤ ENNReal.ofReal (1/10)) {B : Film × Film → Prop}
    (hB : ∀ᵐ y ∂ρ.prod ρ, A y → axis y ∈ G → B y) : (ρ.prod ρ) {y | ¬ B y} ≤ 2⁻¹ := by
  have : IsProbabilityMeasure (ρ.map half) := stored_probability hρ
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have ha : MeasurePreserving axis (ρ.prod ρ) ((ρ.map half).prod (ρ.map half)) := hh.prod hh
  have h1 : (ρ.prod ρ) {y | axis y ∉ G} ≤ ENNReal.ofReal (1/10) := by
    have e : (ρ.prod ρ) {y | axis y ∉ G} = ((ρ.map half).prod (ρ.map half)) Gᶜ :=
      ha.measure_preimage hG.compl.nullMeasurableSet
    rw [e,← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [probReal_compl_eq_one_sub hG]
    linarith
  calc (ρ.prod ρ) {y | ¬ B y} ≤ (ρ.prod ρ) ({y | ¬ A y} ∪ {y | axis y ∉ G}) := by
        refine measure_mono_ae ?_
        filter_upwards [hB] with y hy hn
        by_contra hc
        rw [mem_union,not_or] at hc
        exact hn (hy (not_not.mp hc.1) (not_not.mp hc.2))
    _ ≤ ENNReal.ofReal (1/10) + ENNReal.ofReal (1/10) :=
        (measure_union_le _ _).trans (add_le_add hA h1)
    _ ≤ ENNReal.ofReal 2⁻¹ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]

end JoinChain

open JoinChain in
theorem chainSupply : ChainSupply := by
  intro α ρ _ hρ μ S f v ρ₀ δ e P U Gₛ hS hδ hδe hPB Z D₀ hZ hD₀
  obtain ⟨_,Λ,-,hΛ,hlong⟩ := regularSupply S f v ρ₀ δ e P U Gₛ hS hδ hPB Z 4 1 D₀ hZ le_rfl
    zero_le_one hD₀
  let D := 24 + Λ + D₀
  let K := D + Λ + 3
  have hD : 24 ≤ D := by simp only [D]; linarith
  obtain ⟨C,_,hC,-,hscale⟩ := regularSupply S f v ρ₀ δ e P U Gₛ hS hδ hPB Z K 1 D₀ hZ
    (by simp only [K]; linarith) zero_le_one hD₀
  let C₁ := 10 + Λ + 6*C
  refine ⟨D,C₁,hD,by simp only [C₁]; linarith,fun ξ w hξ hξ1 hw => ?_⟩
  let η := w/40
  have hη : 0 < η := by positivity
  obtain ⟨δ₁,hδ₁,hL⟩ := hlong η hη
  obtain ⟨_,-,hJ⟩ := hscale η hη
  let q := 6*(2+7*C)/ξ
  have hq : 0 < q := by positivity
  let A := 300 + 12/δ₁ + 6*C + q^2
  have hdδ : 0 < 12/δ₁ := by positivity
  have hA : 300 ≤ A := by simp only [A]; nlinarith [sq_nonneg q]
  obtain ⟨d,hd,hnest⟩ := nearest_nested hS (by linarith : 3 ≤ A)
  refine ⟨d,hd,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hL,
    tendsto_natCast_atTop_atTop.eventually hJ,eventually_ge_atTop 1,
    ModelCount.radii_eventually (e := e) hδ (eventually_ge_atTop S.t₀),
    ModelCount.radii_eventually (e := e) hδ (eventually_ge_atTop 16),
    ModelCount.radii_eventually (e := e) hδ (Interior.sep_width hS one_pos)]
    with n hL hJ hn ht₀ h16 hW1 Dₛ H h t t₁ x l G centres I T Y p hDₛ h1t hh hidx hmeas hIT hY hp
      R hR hgood
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hrange {j} (hj : j ∈ indices δ e n) := radius_range (hδ.le.trans hδe.le) hn' hj
  -- the estimates at a sound radius
  have joined : ∀ j ∈ indices δ e n, ∀ X, Sound U (Gₛ Dₛ) ρ₀ Z Dₛ j t x X →
      (∃ X₁, RegularAxis X₁ ∧ SeenFrom (gridTime (radius j) (nearest S (radius j) t x) - 3*radius j)
        (gridSite S (radius j) (nearest S (radius j) t x)) X₁ X) →
      Joined S v K C (radius j) t x X := by
    rintro j hj X ⟨Y₀,z,-,hs,hz,hz'⟩ ⟨X₁,-,h₁⟩
    have hr : 0 < radius j := by linarith [h16 j hj]
    have hW : 1 ≤ S.W (radius j) := by simpa using hW1 j hj
    have k₁ := abs_le.mp (nearest_time S hr t x)
    refine ⟨X₁,h₁,(hJ Dₛ hDₛ j (hrange hj).1 (hrange hj).2 (Y₀,z) hz hz' true).1 X₁ _ _
      (seen_move hs h₁) (abs_le.mpr ⟨by linarith,by linarith⟩) ?_⟩
    push_cast
    rw [one_mul]
    exact nearest_site hW t x
  have long : ∀ j ∈ indices δ e n, ∀ X, Sound U (Gₛ Dₛ) ρ₀ Z Dₛ j t x X →
      Long S v D₀ Λ δ₁ η ((n:ℝ)^P) (radius j) t x X := by
    rintro j hj X ⟨Y₀,z,-,hs,hz,hz'⟩
    exact ⟨Y₀,hs,(hL Dₛ hDₛ j (hrange hj).1 (hrange hj).2 (Y₀,z) hz hz' true).2⟩
  have near : ∀ j ∈ indices δ e n, |t₁-t| ≤ radius j/16 := fun j hj => by linarith [h16 j hj]
  -- the count sees the witnesses after new clocks
  have seen : ∀ j ∈ R, ∀ᵐ y ∂ρ.prod ρ,
      Sound U (Gₛ Dₛ) ρ₀ Z Dₛ j t x (renew S D j (nearest S (radius j) t x) Y (axis y)) →
      axis y ∈ G (radius j) (countCentre S (radius j) (nearest S (radius j) t x)) →
        RegularAxis (renew S D j (nearest S (radius j) t x) Y (axis y)) ∧
        FiniteSearch (renew S D j (nearest S (radius j) t x) Y (axis y)) ∧
        renew S D j (nearest S (radius j) t x) Y (axis y) ∈ I j (nearest S (radius j) t x) ∧
        ∃ (L R : Bool → History) (i k : Bool → ℤ) (s s' : Bool → ℝ),
          Replaced v H (6*radius j) (S.W (6*radius j)) K (Λ+2) C D (h + C*S.B (6*radius j))
            (S.B (6*radius j)) (gridCutTime S (radius j) t x-3*radius j)
            (gridCutTime S (radius j) t x-6*radius j) (gridCutTime S (radius j) t x+6*radius j)
            (gridCutSite S (radius j) t x)
            (siteWindow (gridCutSite S (radius j) t x) (D*S.W (radius j))) Y
            (renew S D j (nearest S (radius j) t x) Y (axis y)) (rewards l) L R i k s s' ∧
          ∀ j c, ((L j).On none c → (p j).On none c ∧ (L j).site c = (p j).site c) ∧
            ((R j).On none c → (p j).On none c ∧ (R j).site c = (p j).site c) := by
    intro j hj
    have hji := hR hj
    obtain ⟨hhB,hin,hc,hT⟩ := hidx j hji
    obtain ⟨hcY,hall⟩ := hY j (nearest S (radius j) t x) (ht₀ j hji)
    have hW : 1 ≤ S.W (radius j) := by simpa using hW1 j hji
    filter_upwards [hall] with y hy hs hg
    obtain ⟨hcal,hag,hloc⟩ := hy
    obtain ⟨hE,hrep⟩ := evidenceSupply S f v K D₀ C C₁ Λ δ₁ η D H ((n:ℝ)^P) h (radius j) t t₁ x l
      Y _ p hS (ht₀ j hji) hW hD₀ (by linarith) (by linarith) (by linarith)
      (by simp only [K]; linarith) (by simp only [K]; linarith) (by simp only [C₁]; linarith)
      (by simp only [C₁]; linarith) hh hhB hin (near j hji) (cuttingPlanarity _ hcY.regular).1
      (cuttingPlanarity _ hcal.regular).1 (joined j hji _ (hgood j hj).1 hcY.seen)
      (joined j hji _ hs hcal.seen) (long j hji _ (hgood j hj).1) hp hcY.reached hcal.reached
      hcal.quiet hag
    exact ⟨hcal.regular,hcal.search,((hIT j hji _ hc).1 _ hcal.regular).mpr
      ⟨(hloc (hT _).2.1).mpr hg,hE⟩,hrep⟩
  have hG := fun j hj => (hidx j hj).2.2.2 (countCentre S (radius j) (nearest S (radius j) t x))
  refine ⟨fun j => nearest S (radius j) t x,fun j hj => ⟨(hidx j (hR hj)).2.2.1,?_,
    fun j' hj' hjj => ?_⟩⟩
  · refine half_of hρ (hmeas _ _).1 (two_tests hρ (hG j (hR hj)).1 (hG j (hR hj)).2.2
      (hgood j hj).2.1 ?_)
    filter_upwards [seen j hj] with y hy hs hg
    exact (hy hs hg).2.2.1
  have hji := hR hj
  have hji' := hR hj'
  have hW : 1 ≤ S.W (radius j) := by simpa using hW1 j hji
  have hW' : 1 ≤ S.W (radius j') := by simpa using hW1 j' hji'
  have hr : 0 < radius j := by linarith [h16 j hji]
  have hr' : 0 < radius j' := by linarith [h16 j' hji']
  obtain ⟨a₁,a₂,a₃⟩ := hnest j' j (ht₀ j' hji') hW' hjj
  refine ⟨a₃ D t x (by linarith),half_of hρ ((hmeas _ _).1.inter (hmeas _ _).2)
    (two_tests hρ (hG j' hji').1 (hG j' hji').2.2 (hgood j' hj').2.1 ?_)⟩
  -- the sizes
  have z₁ : 300*radius j' ≤ radius j := (mul_le_mul_of_nonneg_right hA hr'.le).trans a₁
  have z₂ : 12*radius j' ≤ δ₁*radius j := by
    have : 12/δ₁*radius j' ≤ radius j := (mul_le_mul_of_nonneg_right
      (by simp only [A]; nlinarith [sq_nonneg q]) hr'.le).trans a₁
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ₁] at this
    linarith
  have z₃ : S.W (radius j') ≤ S.W (radius j) := by nlinarith
  have hW6 : S.W (6*radius j') ≤ 6*S.W (radius j') := by
    have := width_ratio hS (ht₀ j' hji') (show radius j' ≤ 6*radius j' by linarith)
    rwa [mul_div_cancel_right₀ _ hr'.ne'] at this
  have z₄ : C*S.W (6*radius j') ≤ S.W (radius j) := by
    have : 6*C*S.W (radius j') ≤ S.W (radius j) := (mul_le_mul_of_nonneg_right
      (by simp only [A]; nlinarith [sq_nonneg q]) (by linarith)).trans a₂
    nlinarith
  have b₀ := hS.pos _ hr
  have b₀' := hS.pos _ hr'
  have b₆ : S.B (6*radius j') ≤ 6*S.B (radius j') := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    change S.B (6*radius j')^2 ≤ 6*S.B (radius j')^2 at hW6
    nlinarith [sq_nonneg (S.B (radius j'))]
  have b₁ : q*S.B (radius j') ≤ S.B (radius j) := by
    refine abs_le_of_sq_le_sq' ?_ b₀.le |>.2
    have : q^2*S.W (radius j') ≤ S.W (radius j) := (mul_le_mul_of_nonneg_right
      (by simp only [A]; linarith) (by linarith)).trans a₂
    rw [mul_pow]
    exact this
  have z₅ : 2*(h + C*S.B (6*radius j')) + 5*(C*S.B (6*radius j')) ≤ ξ*S.B (radius j) := by
    have k₁ := (hidx j' hji').1
    have k₂ : ξ*(q*S.B (radius j')) ≤ ξ*S.B (radius j) := mul_le_mul_of_nonneg_left b₁ hξ.le
    have k₃ : ξ*(q*S.B (radius j')) = 6*(2+7*C)*S.B (radius j') := by
      simp only [q]; field_simp
    have k₄ : C*S.B (6*radius j') ≤ C*(6*S.B (radius j')) :=
      mul_le_mul_of_nonneg_left b₆ (by linarith)
    nlinarith
  obtain ⟨hhB,hin,hc,-⟩ := hidx j hji
  obtain ⟨i,p₁,p₂,s₀,hs₀,hc₁,hc₂,hs₁,hs₂,hfail⟩ := (hgood j hj).2.2
  have t₂ := abs_le.mp (nearest_time S hr t x)
  have y₂ := abs_le.mp (nearest_site hW t x)
  have hwin := window hr hW hD₀ hhB hin (near j hji) (long j hji _ (hgood j hj).1) hp
  filter_upwards [seen j' hj'] with y hy hs hg
  obtain ⟨c₁,c₂,c₃,L,R',i',k',s,s',hrep,hsites⟩ := hy hs hg
  refine ⟨c₃,?_⟩
  obtain ⟨g,hg₁,hg₂⟩ := (hIT j hji _ hc).2 _ c₁ c₂ i
  refine hg₂ (visibleSupply S f v K D₀ C (Λ+2) Λ δ₁ η D D₀ H ((n:ℝ)^P) h ξ (w/20) w (radius j)
    (radius j') t t₁ x l Y _ L R' i' k' s s' hS (ht₀ j' hji') hW' hD₀ le_rfl (by linarith) hη.le
    (by positivity) hξ hξ1 (by linarith) (by simp only [D]; linarith) hin (near j hji) z₁ z₂ z₃
    z₄ z₅ (long j hji _ (hgood j hj).1) c₂ hrep ?_ i p₁ p₂ s₀ hs₀ hc₁ hc₂ hs₁ hs₂
    (hfail.imp id fun k => ⟨by simp only [η]; linarith,k⟩) g hg₁)
  have stay : ∀ m c, (p m).On none c →
      time c ∈ Icc (gridCutTime S (radius j) t x-6*radius j)
        (gridCutTime S (radius j) t x-6*radius j+12*radius j) →
      (p m).site c ∈ siteWindow (gridCutSite S (radius j) t x) ((D-1)*S.W (radius j)) := by
    intro m c hon ht
    change _ ≤ gridCutTime S (radius j) t x - t ∧ gridCutTime S (radius j) t x - t ≤ _ at t₂
    change _ ≤ (gridCutSite S (radius j) t x:ℝ) - x ∧ (gridCutSite S (radius j) t x:ℝ) - x ≤ _
      at y₂
    have k := abs_le.mp (hwin m c hon
      (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    have k₂ : (Λ+1)*S.W (radius j) ≤ (D-1)*S.W (radius j) :=
      mul_le_mul_of_nonneg_right (by simp only [D]; linarith) (by linarith)
    change |((p m).site c:ℝ) - gridCutSite S (radius j) t x| ≤ (D-1)*S.W (radius j)
    exact abs_le.mpr ⟨by linarith [k.1],by linarith [k.2]⟩
  exact fun m => ⟨fun c hon ht => by
      obtain ⟨o₁,o₂⟩ := (hsites m c).1 hon
      rw [o₂]; exact stay m c o₁ ht,fun c hon ht => by
      obtain ⟨o₁,o₂⟩ := (hsites m c).2 hon
      rw [o₂]; exact stay m c o₁ ht⟩

end TetrominoDeposition.Exchange
