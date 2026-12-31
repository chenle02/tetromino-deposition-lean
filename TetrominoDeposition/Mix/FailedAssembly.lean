/-
Le Chen. The sum over the change of colour. The tests of the
levels give the cost of a contact with a failed local test, E:mix-22, at the change of colour
and with offsets. Book, Chapter 19, L:mix-a14.
-/
module

public import TetrominoDeposition.Mix.LevelTestsTarget
public import TetrominoDeposition.Mix.FieldTouch
public import TetrominoDeposition.Mix.FailedTouchOffsetTarget
public import TetrominoDeposition.Mix.RoughSum

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v

/-- The part of `LevelTests` after its constants. -/
def LevelBody (om C c Dl : ℝ) : Prop :=
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (i : ℤ) (b : Time) (L : ℕ),
      let R : ℕ → Time := levelRad L
      let Z : ℕ → Set ℤ := fun J => slabSites i (R J)
      ∀ F₀ : Set ClockField, IsLocal (strip (Z 0) (X.physical (b - R 0 : Time)) (X.physical b)) F₀ →
      ∃ Φ D : ℕ → Set ClockField, Φ 0 = F₀ ∧
        (∀ J, IsLocal (strip (Z J) (X.physical (b - R J : Time)) (X.physical b)) (Φ J)) ∧
        (∀ J, MeasurableSet (D J)) ∧
        (∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ (J+1)} ≤ ENNReal.ofReal
          (C * Real.exp (-(c * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)))))) ∧
        (∀ J, ∀ᵐ ω ∂X.law, (∀ J', J < J' → clocksOf X.N X.B ω ∉ Φ J') →
          redrawChance X.law X.N X.B (Z J) (X.physical (b - R J : Time)) (X.physical b) (D J)
            (clocksOf X.N X.B ω) ≤ 1/2) ∧
        ∀ J, ∀ᵐ w ∂(X.law.prod X.law),
          let x := clocksOf X.N X.B w.1
          let x' := boxRedraw X (Z J) (b - R J) b x (clocksOf X.N X.B w.2)
          (∀ J', J < J' → x ∉ Φ J') →
            (∀ y z : ℤ, |(y:ℝ) - i| ≤ R J → |(z:ℝ) - i| ≤ R J →
              |layerBest X.d (fieldE X x) (fieldS X x) true b y -
                layerBest X.d (fieldE X x) (fieldS X x) true b z| ≤ Dl * R J) ∧
            (x' ∉ D J → ∃ (A : Time) (K G : ℝ), 0 ≤ G ∧ 2 * (2*K + G) ≤ Dl * R J ∧
              BoxPair X.d (fieldE X x) (fieldE X x') (fieldS X x) (fieldS X x') A (b - R J) b i
                (R J) K G)

lemma levelRad_coe (L J : ℕ) : ((levelRad L J : Time) : ℝ) = 2 ^ (L + 9 * J) := by
  simp [levelRad]

lemma levelRad_one (L J : ℕ) : 1 ≤ ((levelRad L J : Time) : ℝ) := by
  rw [levelRad_coe]
  exact one_le_pow₀ one_le_two

lemma contact_mono {d : ℝ} {n : Counts} {w : Noise} {T r : Time} {m : ℕ} {p h h' : ℝ}
    (hh : h ≤ h') (H : PathContact d n w T r m p h) : PathContact d n w T r m p h' := by
  have near : ∀ i, pathNear d n w T r m p h i → pathNear d n w T r m p h' i := fun i hi =>
    le_trans (WithBot.coe_le_coe.2 (by linarith)) hi
  exact ⟨near _ H.1,near _ H.2⟩

lemma price_series {c om : ℝ} (hc : 0 < c) (hom : om < 1) :
    Summable fun l : ℕ => Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) := by
  have h := (rough_series (K := 1) (D := 0) hc (show om < (om+1)/2 by linarith)
    (by linarith) zero_le_one le_rfl).mul_right (Real.exp 1)⁻¹
  refine h.congr fun l => ?_
  rw [zero_mul, add_zero, Real.one_rpow, one_mul, mul_one, mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]

/-- The chance of a failure at the level J. -/
def levelPrice (om C c q : ℝ) (L : ℕ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal q
  | J+1 => ENNReal.ofReal (C * Real.exp (-(c * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)))))

lemma level_injective (L : ℕ) : Injective fun J : ℕ => L + 9 * (J+1) := fun a b h => by
  simp only at h
  omega

lemma levelPrice_sum {om C c : ℝ} (hc : 0 < c) (hom : om < 1) (q : ℝ) (L : ℕ) :
    ∑' J, levelPrice om C c q L J ≠ ⊤ := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,?_⟩
  exact (((price_series hc hom).comp_injective (level_injective L)).mul_left C).tsum_ofReal_ne_top

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} {m : ℕ}

/-- The score down to age zero is the best reward of the layer. -/
lemma score_layer : ∀ᵐ ω ∂X.law, ∀ (t : Time) (y : ℤ),
    X.score 0 t 0 y ω = layerBest X.d (eClocks X ω) (sNoise X ω) true t y := by
  filter_upwards [read_all X, Cell.search_event (Bridge.noise_law X).clocks] with ω hω hg t y
  have h := layer_spec hg.1 X.d (sNoise X ω) true t y
  obtain ⟨c,i,hc⟩ := h.1
  refine (hω.whole t y).unique ⟨⟨(c,i,_),hc,rfl⟩,?_⟩
  rintro _ ⟨⟨c',i',q'⟩,h',rfl⟩
  exact h.2 c' i' q' h'

/-- Over the changes of colour the parts of a contact sum to at most its chance. -/
lemma touch_parts (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) :
    ∑' k : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ touchField X T r m a k h} ≤
      X.law (touches X T r m a h) := by
  refine le_trans (tsum_le_tsum fun k => measure_mono_ae ?_)
    (Cell.ContactSplit.cut_sum X.clocks (X.physical T) (X.physical r) m a (touches X T r m a h))
  filter_upwards [Cell.search_event X.clocks.1] with ω hg hk
  exact ⟨hk.1,((touchField_iff X hr hm hg.1 (X.B ω)).1 hk).2⟩

variable {om C c Dl : ℝ}

/-- One change of colour k. The allowance H may depend on the clocks, if the flat best rewards at
the end of the box bound it. -/
lemma one_cut (hc : 0 < c) (hom : om < 1) (body : LevelBody.{v} om C c Dl)
    (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) (x : ℤ) (u : Time) (L : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)}
    (hF : ∀ i, MeasurableSet (F i)) (hFq : ∀ i, X.law.real (boxFails X (2 ^ L) (r - u) F i) ≤ q)
    {H : S → ℝ} (hH : ∀ᵐ ω ∂X.law, ∀ R : ℝ, 1 ≤ R →
      (∀ y z : ℤ, |(y:ℝ) - (touchCut X T r m a ω + x : ℤ)| ≤ R →
        |(z:ℝ) - (touchCut X T r m a ω + x : ℤ)| ≤ R →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true (r - u) y -
          layerBest X.d (eClocks X ω) (sNoise X ω) true (r - u) z| ≤ Dl * R) →
      H ω ≤ h + Dl * R) (k : ℤ) :
    X.law ({ω | touchCut X T r m a ω = k ∧ ω ∈ touches X T r m a (H ω)} ∩
        boxFails X (2 ^ L) (r - u) F (k + x)) ≤
      ∑' J, 2 * (levelPrice om C c q L J * X.law {ω | clocksOf X.N X.B ω ∈
        touchField X T r m a k (h + 2 * Dl * (levelRad L J : Time))}) := by
  have hb : r - u ≤ r := tsub_le_self
  obtain ⟨Φ,D,h0,hΦ,hD,price,half,pair⟩ := body S X (k + x) (r - u) L
    (boxTest X (closeSites (k + x) ((2 ^ L : Time) : ℝ)) (r - u - 2 ^ L) (r - u) (F (k + x)))
    (boxTest_local X (hF (k + x)))
  have loc := boxFails_local X (2 ^ L) (r - u)
  have hp : ∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≤ levelPrice om C c q L J := by
    rintro (_ | J)
    · refine (measure_mono_ae ?_).trans
        ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 (hFq (k + x)))
      filter_upwards [loc] with ω hω hx
      change clocksOf X.N X.B ω ∈ Φ 0 at hx
      rw [h0] at hx
      exact (hω _ F).1 hx
    · exact price J
  have hs : ∑' J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≠ ⊤ :=
    ne_top_of_le_ne_top (levelPrice_sum hc hom q L) (tsum_le_tsum hp)
  have key := failed_levels X.clocks (fun J => slabSites (k + x) (levelRad L J : Time))
    (fun J => X.physical (r - u - levelRad L J : Time)) (r := X.physical (r - u : Time))
    (fun J => phys_mono X tsub_le_self) (Φ := Φ) (D := D)
    (E₁ := fun J => touchField X T r m a k (h + Dl * (levelRad L J : Time)))
    (E := fun J => touchField X T r m a k (h + 2 * Dl * (levelRad L J : Time)))
    (G := {ω | touchCut X T r m a ω = k ∧ ω ∈ touches X T r m a (H ω)})
    hΦ hD (fun _ => touchField_meas X _ _ _ _ _ _) (fun _ => touchField_meas X _ _ _ _ _ _) hs half
    (fun J => by
      filter_upwards [Measure.ae_ae_of_ae_prod (pair J), reads_all X, touchPaths S X, hH]
        with ω hω read path hH hG pass
      obtain ⟨ω',flat⟩ := hω.exists
      obtain ⟨hk,ht⟩ := hG
      have hle := hH _ (levelRad_one L J) (by rw [hk]; exact (flat pass).1)
      obtain ⟨e,hcon⟩ := path T r hr m a
      refine (read T r hr m hm a k _).2 ⟨e.symm.trans hk,?_⟩
      exact contact_mono hle ((hcon _).1.1 ht))
    (fun J => by
      filter_upwards [pair J, Measure.quasiMeasurePreserving_fst.ae (reads_all X),
        redraw_reads X (tsub_le_self : r - u - levelRad L J ≤ r - u)
          (slabSites (k + x) (levelRad L J : Time))] with w hw read read' hE pass hn
      obtain ⟨A,K,G,hG,hKG,P⟩ := (hw pass).2 hn
      obtain ⟨hk,hcon⟩ := (read T r hr m hm a k _).1 hE
      refine (read' T r hr m hm a k _).2 ⟨(P.cut hb hr).trans hk,?_⟩
      exact contact_mono (by linarith) (P.contact hG hb hr hcon))
  refine (measure_mono_ae ?_).trans (key.trans
    (tsum_le_tsum fun J => mul_le_mul_right (mul_le_mul_left (hp J) _) _))
  filter_upwards [loc] with ω hω hG
  refine ⟨hG.1,?_⟩
  change clocksOf X.N X.B ω ∈ Φ 0
  rw [h0]
  exact (hω _ F).2 hG.2

/-- **The sum over the change of colour.** -/
theorem cut_loss (hC : 1 ≤ C) (hc : 0 < c) (hom : om < 1) (body : LevelBody.{v} om C c Dl)
    (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) (x : ℤ) (u : Time) (L : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)}
    (hF : ∀ i, MeasurableSet (F i)) (hFq : ∀ i, X.law.real (boxFails X (2 ^ L) (r - u) F i) ≤ q)
    {H : S → ℝ} (hH : ∀ᵐ ω ∂X.law, ∀ R : ℝ, 1 ≤ R →
      (∀ y z : ℤ, |(y:ℝ) - (touchCut X T r m a ω + x : ℤ)| ≤ R →
        |(z:ℝ) - (touchCut X T r m a ω + x : ℤ)| ≤ R →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true (r - u) y -
          layerBest X.d (eClocks X ω) (sNoise X ω) true (r - u) z| ≤ Dl * R) →
      H ω ≤ h + Dl * R) :
    X.law {ω | ω ∈ touches X T r m a (H ω) ∧
        ω ∈ boxFails X (2 ^ L) (r - u) F (touchCut X T r m a ω + x)} ≤
      ENNReal.ofReal (2 * C * q) * X.law (touches X T r m a (h + 2 * Dl * 2 ^ L)) +
      ENNReal.ofReal (2 * C) * ∑' l : ℕ, if L < l then
        ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) *
          X.law (touches X T r m a (h + 2 * Dl * 2 ^ l)) else 0 := by
  let t : ℕ → ℝ≥0∞ := fun l => X.law (touches X T r m a (h + 2 * Dl * 2 ^ l))
  let g : ℕ → ℝ≥0∞ := fun l => if L < l then
    ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) * t l else 0
  have two : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc _ ≤ X.law (⋃ k : ℤ, {ω | touchCut X T r m a ω = k ∧ ω ∈ touches X T r m a (H ω)} ∩
          boxFails X (2 ^ L) (r - u) F (k + x)) :=
        measure_mono (by
          rintro ω ⟨h1,h2⟩
          exact mem_iUnion.2 ⟨_,⟨rfl,h1⟩,h2⟩)
    _ ≤ ∑' k : ℤ, ∑' J, 2 * (levelPrice om C c q L J * X.law {ω | clocksOf X.N X.B ω ∈
          touchField X T r m a k (h + 2 * Dl * (levelRad L J : Time))}) :=
        (measure_iUnion_le _).trans (tsum_le_tsum fun k =>
          one_cut X hc hom body hr hm a h x u L hq hF hFq hH k)
    _ ≤ ∑' J, 2 * (levelPrice om C c q L J * t (L + 9 * J)) := by
        rw [tsum_comm]
        refine tsum_le_tsum fun J => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine (touch_parts X hr hm a _).trans_eq ?_
        rw [levelRad_coe]
    _ = 2 * (ENNReal.ofReal q * t L) +
          ∑' J, ENNReal.ofReal (2 * C) * g (L + 9 * (J+1)) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        refine congrArg₂ _ rfl (tsum_congr fun J => ?_)
        have hl : L < L + 9 * (J+1) := by omega
        simp only [g, ite_eq_left hl, levelPrice]
        rw [ENNReal.ofReal_mul (by linarith : 0 ≤ C), ENNReal.ofReal_mul zero_le_two, ← two]
        ring
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [← mul_assoc, two, ← ENNReal.ofReal_mul zero_le_two]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          nlinarith
        · rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (tsum_comp_le_tsum_of_injective (level_injective L) g) _

/-- **E:mix-22 with offsets**, from the tests of the levels. -/
theorem offset_of_levels (hL : LevelTests.{v}) : FailedTouchOffset.{v} := by
  intro om h0 h1
  obtain ⟨C,c,Dl,hC,hc,hD,body⟩ := hL om h0 h1
  refine ⟨2*C,2*Dl,c,by linarith,by linarith,hc,?_⟩
  intro S _ X T r hr0 hrT m hm a h hh x u hu L q hq F hF hFq
  lift T to Time using r.coe_nonneg.trans hrT
  exact cut_loss X hC hc h1 body (NNReal.coe_le_coe.1 hrT) hm a h x u L hq hF hFq (H := fun _ => h)
    (ae_of_all _ fun ω R hR _ => by nlinarith)

/-- **E:mix-22 at the change of colour**, from the tests of the levels. -/
theorem touch_of_levels (hL : LevelTests.{v}) : FailedTouch.{v} := by
  intro om h0 h1
  obtain ⟨C,c,Dl,hC,hc,hD,body⟩ := hL om h0 h1
  refine ⟨2*C,2*Dl,c,by linarith,by linarith,hc,?_⟩
  intro S _ X T r hr0 hrT m hm a h hh L q hq F hF hFq
  lift T to Time using r.coe_nonneg.trans hrT
  have key := cut_loss X hC hc h1 body (NNReal.coe_le_coe.1 hrT) hm a h 0 0 L hq hF
    (by simpa only [tsub_zero] using hFq)
    (H := fun ω => h + |X.score 0 r 0 (touchCut X T r m a ω) ω -
      X.score 0 r 0 (touchCut X T r m a ω + 1) ω|) (by
      filter_upwards [score_layer X] with ω hω R hR flat
      have := flat (touchCut X T r m a ω) (touchCut X T r m a ω + 1)
        (by rw [add_zero, sub_self, abs_zero]; linarith)
        (by rw [add_zero, Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one]; exact hR)
      rw [tsub_zero] at this
      rw [hω, hω]
      linarith)
  simp only [tsub_zero, add_zero] at key
  exact key

/-- With the tests of the levels, both targets follow from `UniformRange`. -/
theorem failedTouch_supply (h : LevelTestsSupply.{v}) :
    FailedTouchSupply.{v} ∧ FailedTouchOffsetSupply.{v} :=
  ⟨fun hR => touch_of_levels (h hR),fun hR => offset_of_levels (h hR)⟩

end TetrominoDeposition.Mix
