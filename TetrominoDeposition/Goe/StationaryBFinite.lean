/- Two weak limits of the same finite vector of pinned lattice outputs. -/
module

public import TetrominoDeposition.Goe.StationaryBStarts
public import TetrominoDeposition.Goe.StationaryBMax
public import TetrominoDeposition.Goe.StationaryBLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB
open Graphical

variable {T Ω S : Type} [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Cell.Bits}
  {v : ℝ → ℝ} {n : ℕ → ℝ} {h c : ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}
  {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ} {D : ℝ≥0}
  {α : unitInterval} {σ : Gaussian.Law} [IsProbabilityMeasure σ]
  {X : ℕ → Profile ℝ → C(ℝ, ℝ)}

theorem stationary_finite (hm : MarkedClocks α μ N A) (gs : GrowthStationary.{0} α σ)
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop) (hb : LineBrownian Q D B)
    (he : ∀ m Y x, X m Y x = scaledPath (n m) Y x)
    (hx : TendstoInDistribution X atTop (path hb) (fun _ => σ) Q)
    (h : ℝ) (J : Finset ℝ) :
    TendstoInDistribution (fun m => J.restrict ∘ out N A (n m) h) atTop (J.restrict ∘ B)
      (fun _ => (μ.prod μ).prod σ) Q := by
  let ν := (μ.prod μ).prod σ
  let Y := fun m (p : Sample T) => Ages.repin (raw N A (n m) h p)
  have law (m : ℕ) : HasLaw (Y m) σ ν := by
    have proj : HasLaw (Prod.map Prod.snd (id : Profile ℝ → Profile ℝ)) (μ.prod σ) ν := by
      refine ⟨(measurable_snd.prodMap measurable_id).aemeasurable, ?_⟩
      unfold ν
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id]
      simp
    exact (gs T μ N A hm (n m * h).toNNReal).comp proj
  let W := fun m => X m ∘ Y m
  have hw (m : ℕ) : HasLaw (W m) (σ.map (X m)) ν :=
    (show HasLaw (X m) (σ.map (X m)) σ from ⟨hx.forall_aemeasurable m, rfl⟩).comp (law m)
  have hwc : TendstoInDistribution W atTop (path hb) (fun _ => ν) Q := by
    refine ⟨fun m => (hw m).aemeasurable, hx.aemeasurable_limit, ?_⟩
    convert hx.tendsto using 1
    funext m
    exact Subtype.ext (hw m).map_eq
  have val (m : ℕ) (p : Sample T) (y : ℝ) :
      out N A (n m) h p y = W m p (site (n m) (index (n m) y)) := (he _ _ _).symm
  apply weak
  · intro m
    refine aemeasurable_pi_iff.mpr fun i => ?_
    change AEMeasurable (fun p => out N A (n m) h p i) ν
    simp_rw [val]
    exact (ContinuousMap.measurable_eval _).comp_aemeasurable (hw m).aemeasurable
  · exact ((Finset.measurable_restrict J).comp hb.measurable).aemeasurable
  intro δ hd C hc
  obtain ⟨U, _, hu, hle⟩ := closed_upper hwc (fun m => J.restrict ∘ out N A (n m) h)
    (J.restrict ∘ B) (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) (δ := δ)
    (fun _ => Eventually.of_forall fun _ => by simp [hd.le]) (fun _ => True)
    (Eventually.of_forall fun s _ m w htm _ ho => by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simp only [Function.comp_apply, Finset.restrict, val]
      have hm' := (sites hp hn (i : ℝ)).comp htm
      exact (continuous_eval.tendsto (path hb s, (i : ℝ))).comp (ho.prodMk_nhds hm')) hc
  exact hle.trans (add_le_add (measure_mono_ae (hu.mono fun _ h hU => h hU trivial)) le_rfl)

def Captured (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (R y : ℝ) : Prop :=
  |y| < R ∧ IsGreatest (range fun x => b x + k x y) (forward k b y) ∧
    ∃ x, |x| < R ∧ b x + k x y = forward k b y

lemma captured_atTop {k : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {y : ℝ}
    (hg : IsGreatest (range fun x => b x + k x y) (forward k b y))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) : ∀ᶠ j in atTop, Captured k b (r j) y := by
  obtain ⟨x, hx⟩ := hg.1
  filter_upwards [hr.eventually (eventually_gt_atTop |y|),
    hr.eventually (eventually_gt_atTop |x|)] with j hy h using ⟨hy, hg, x, h, hx⟩

omit [MeasurableSpace T] in
private lemma one_level {m : ℕ → ℕ} {w : ℕ → Sample T} {R y : ℝ}
    {I : ℕ → T × T → C(Square R, ℝ)} {L : C(Square R, ℝ)}
    {b : C(ℝ, ℝ)} {k : ℝ → ℝ → ℝ} (hh : 0 < h)
    (hp : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (he : ∀ i Y x, X i Y x = scaledPath (n i) Y x)
    (ht : Tendsto (fun j => Prod.map (I (m j)) (X (m j)) (w j)) atTop (𝓝 (L,b)))
    (hl : ∀ x y, L (x,y) = k x y) (hc : Captured k b R y)
    (hg : ∀ j, good (N (w j).1.2) ∧
      (|site (n (m j)) (index (n (m j)) y)| ≤ R ∧
        Inside N A (n (m j)) h R (w j) (index (n (m j)) y)) ∧
      SliceApproximation (wholeAxis N A (w j).1) c (n (m j)) h R (tol j) (I (m j) (w j).1)) :
    Tendsto (fun j => level N A c (n (m j)) h (w j) (index (n (m j)) y)) atTop
      (𝓝 (forward k b y)) := by
  refine test_limit (n := n ∘ m) (I := fun j => I (m j) (w j).1)
    (X := fun j => X (m j) (w j).2) (fun j => hp _) (hn.comp hm) hc.1 ht
    (fun j => test_level (hp _) hh (hg j).1 (he _ _) (hg j).2.1.1 (hg j).2.2 (hg j).2.1.2)
    ?_ ?_
  · intro x
    rw [hl]
    exact hc.2.1.2 ⟨x, rfl⟩
  · obtain ⟨x, hx, hv⟩ := hc.2.2
    refine ⟨⟨x, abs_le.mp hx.le⟩, hx, ?_⟩
    rw [hl]
    exact hv


/-- Apply the closed-set estimate on a square that already captures the lattice
winners except with probability δ/2. The limit maximizers may still be outside. -/
private lemma on_square {R : ℝ} (hR : 1 ≤ R)
    (hh : 0 < h) (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hb : LineBrownian Q D B) (he : ∀ m Y x, X m Y x = scaledPath (n m) Y x)
    (hx : TendstoInDistribution X atTop (path hb) (fun _ => σ) Q)
    (lim : StationarySliceLimit μ N A c n h P K) (J : Finset ℝ)
    {δ : ℝ} (hd : 0 < δ)
    (hgood : ∀ᶠ m in atTop, Often ((μ.prod μ).prod σ) (δ/2) (fun p =>
      good (N p.1.2) ∧ ∀ y ∈ insert 0 J, |site (n m) (index (n m) y)| ≤ R ∧
        Inside N A (n m) h R p (index (n m) y)))
    {C : Set (J → ℝ)} (hc : IsClosed C) :
    ∃ U : Set (Ω × S), NullMeasurableSet U (P.prod Q) ∧
      (∀ᵐ q ∂P.prod Q, q ∈ U →
        (∀ y ∈ insert 0 J, Captured (step h (K q.1)) (B q.2) R y) →
        J.restrict (pinned (step h (K q.1)) (B q.2)) ∈ C) ∧
      limsup (fun m => ((μ.prod μ).prod σ) ((J.restrict ∘ out N A (n m) h) ⁻¹' C)) atTop ≤
        (P.prod Q) U + ENNReal.ofReal δ := by
  obtain ⟨I,L,hL,hconv,hclose⟩ := lim R hR
  let G := fun j m (p : Sample T) =>
    (good (N p.1.2) ∧ ∀ y ∈ insert 0 J, |site (n m) (index (n m) y)| ≤ R ∧
      Inside N A (n m) h R p (index (n m) y)) ∧
    SliceApproximation (wholeAxis N A p.1) c (n m) h R (tol j) (I m p.1)
  have hg (j : ℕ) : ∀ᶠ m in atTop, Often ((μ.prod μ).prod σ) δ (G j m) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hclose _ (tol_pos j))
    rw [ENNReal.toReal_zero] at ht
    filter_upwards [hgood, ht.eventually_le_const (half_pos hd)] with m hm ha
    have h : Often (μ.prod μ) (δ/2) (fun w =>
        SliceApproximation (wholeAxis N A w) c (n m) h R (tol j) (I m w)) := ha
    have hf : HasLaw Prod.fst (μ.prod μ) ((μ.prod μ).prod σ) :=
      ⟨measurable_fst.aemeasurable, by simp⟩
    exact (hm.and (h.pull hf)).enlarge (by linarith)
  refine closed_upper (joint hconv hx) (fun m => J.restrict ∘ out N A (n m) h)
    (fun q => J.restrict (pinned (step h (K q.1)) (B q.2))) G ?_ (δ := δ) hg
    (fun q => ∀ y ∈ insert 0 J, Captured (step h (K q.1)) (B q.2) R y) ?_ hc
  · intro j l hj m p hg
    refine ⟨hg.1, ?_⟩
    intro i i' hi hi'
    have hs := hg.2 i i' hi hi'
    exact ⟨hs.1, hs.2.trans (tol_anti hj)⟩
  · refine Eventually.of_forall fun q hq m w htm hw ht => ?_
    have hpoint (y : ℝ) (hy : y ∈ insert 0 J) :
        Tendsto (fun j => level N A c (n (m j)) h (w j) (index (n (m j)) y)) atTop
          (𝓝 (forward (step h (K q.1)) (B q.2) y)) :=
      one_level (I := I) (b := path hb q.2) hh hp hn htm he ht (hL q.1) (hq y hy)
        (fun j => ⟨(hw j).1.1, (hw j).1.2 y hy, (hw j).2⟩)
    refine tendsto_pi_nhds.mpr fun y => ?_
    change Tendsto (fun j => out N A (n (m j)) h (w j) y) atTop (𝓝 _)
    simp_rw [out_eq N A c (hp _)]
    exact (hpoint _ (Finset.mem_insert_of_mem y.2)).sub (hpoint 0 (Finset.mem_insert_self _ _))

/-- The common finite vector converges to the forward action pinned at zero. -/
theorem candidate_finite (lattice : LatticeTarget.{0}) (growth : LineGrowth)
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hs : Cell.StationaryRoughness.{0} α c σ) (gs : GrowthStationary.{0} α σ)
    (hh : 0 < h) (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hb : LineBrownian Q D B) (he : ∀ m Y x, X m Y x = scaledPath (n m) Y x)
    (hx : TendstoInDistribution X atTop (path hb) (fun _ => σ) Q)
    (lim : StationarySliceLimit μ N A (v 0) n h P K) (strip : StationarySliceStrip P K h)
    (J : Finset ℝ) :
    TendstoInDistribution (fun m => J.restrict ∘ out N A (n m) h) atTop
      (J.restrict ∘ fun q : Ω × S => pinned (step h (K q.1)) (B q.2))
      (fun _ => (μ.prod μ).prod σ) (P.prod Q) := by
  refine weak (stationary_finite hm gs hp hn hb he hx h J).forall_aemeasurable
    ((Finset.measurable_restrict J).comp_aemeasurable (pinned_meas lim hb)) ?_
  intro δ hd C hc
  obtain ⟨R₀,hR⟩ := tight_starts lattice ha hv hm hs hh hp hn (insert 0 J) (half_pos hd)
  let r := fun j : ℕ => max 1 (max R₀ (j : ℝ))
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun _ => le_max_of_le_right (le_max_right _ _)) tendsto_natCast_atTop_atTop
  refine exhaust (fun j q => ∀ y ∈ insert 0 J,
    Captured (step h (K q.1)) (B q.2) (r j) y) ?_ ?_
  · filter_upwards [max_ae growth hh lim strip hb] with q hq
    exact (eventually_all_finset _).mpr fun y _ => captured_atTop (hq.2 y) hr
  · intro j
    exact on_square (R := r j) (le_max_left _ _) hh hp hn hb he hx lim J hd
      (hR _ (le_max_of_le_right (le_max_left _ _))) hc

end StationaryB
end TetrominoDeposition.Goe
