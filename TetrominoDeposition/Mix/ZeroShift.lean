/-
Le Chen. Translation at fraction zero, and the contraction in the mean. The clocks and the
noise have one law, so that law does not change under a shift. The evolution commutes with
shifts and with constants. Hence the mean bond difference of two jointly stationary profiles
is the same at all bonds, and by the window bound it does not increase with the age. Book,
Chapter 14, L:power-contraction.
-/
module

public import TetrominoDeposition.Mix.ZeroWindow
import TetrominoDeposition.Cell.TwoProfiles.Search.Coins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed

section Law

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {P : Measure S} {Q : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : S → Counts} {W : S → Noise} {N' : T → Counts} {W' : T → Noise}

omit [IsProbabilityMeasure P] in
/-- The clocks and the noise seen from the site d. -/
lemma clocks_shift (h : BrownianClocks P N W) (d : ℤ) :
    BrownianClocks P (fun ω => shift d (N ω)) (fun ω => shift d (W ω)) := by
  have inj : Injective fun i : ℤ => i + d := add_left_injective d
  have m₁ : Measurable fun n : Counts => shift d n :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have m₂ : Measurable fun w : Noise => shift d w :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  obtain ⟨⟨a,b,c,e,f⟩,g,i,j,k⟩ := h
  refine ⟨⟨m₁.comp a,?_,c.precomp inj,fun x => e (x+d),fun x => f (x+d)⟩,m₂.comp g,
    i.comp m₁ m₂,j.precomp inj,fun x => k (x+d)⟩
  filter_upwards [b] with ω hω x
  exact hω (x+d)

omit [IsProbabilityMeasure Q] in
/-- All Brownian motions have one law on path space. -/
lemma brownian_law {B : S → Time → ℝ} {B' : T → Time → ℝ} (mB : Measurable B)
    (mB' : Measurable B') (h : IsBrownianReal (fun t ω => B ω t) P)
    (h' : IsBrownianReal (fun t ω => B' ω t) Q) : P.map B = Q.map B' := by
  have l : IsProjectiveLimit (P.map B) (fun I : Finset Time => P.map fun ω => I.restrict (B ω)) :=
    isProjectiveLimit_map (X := fun t ω => B ω t) mB.aemeasurable
  refine l.unique fun I => ?_
  rw [Measure.map_map (Finset.measurable_restrict I) mB']
  exact (h'.hasLaw I).map_eq.trans (h.hasLaw I).map_eq.symm

/-- The clocks and the noise together have one law. -/
theorem input_law (h : BrownianClocks P N W) (h' : BrownianClocks Q N' W') :
    P.map (fun ω => (N ω,W ω)) = Q.map fun ω => (N' ω,W' ω) := by
  have a : P.map N = Q.map N' := (independent_family h.1.2.2.1 h'.1.2.2.1 (fun _ => h.1.1.eval)
    (fun _ => h'.1.1.eval) fun i => site_law h.1 h'.1 i i).map_eq
  have b : P.map W = Q.map W' := (independent_family h.2.2.2.1 h'.2.2.2.1 (fun _ => h.2.1.eval)
    (fun _ => h'.2.1.eval) fun i =>
      brownian_law h.2.1.eval h'.2.1.eval (h.2.2.2.2 i) (h'.2.2.2.2 i)).map_eq
  rw [(indepFun_iff_map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable).1 h.2.2.1,
    (indepFun_iff_map_prod_eq_prod_map_map h'.1.1.aemeasurable h'.2.1.aemeasurable).1 h'.2.2.1,
    a, b]

end Law

section Reader

variable {n : Counts} {w : Noise}

lemma Regular.shift (h : Regular n w) (d : ℤ) : Regular (shift d n) (shift d w) :=
  ⟨TwoProfiles.good_shift h.1 d,fun i => h.2 (i+d)⟩

lemma reader_unique (h : Regular n w) {f : Profile ℝ} {k : ℤ → Time → ℝ}
    (hk : NoisePath 0 n w f k) : k = reader (n,w,f) :=
  ((noiseConstruction 0).choose_spec.2 n h.1 w h.2 f).2.1 k hk

/-- The evolution commutes with shifts. -/
lemma reader_shift (h : Regular n w) (f : Profile ℝ) (d x : ℤ) (t : Time) :
    reader (shift d n,shift d w,shift d f) x t = reader (n,w,f) (x+d) t := by
  have p : NoisePath 0 (shift d n) (shift d w) (shift d f)
      (fun x => reader (n,w,f) (x+d)) := by
    intro i
    obtain ⟨a,b,c,e⟩ := reader_path h f (i+d)
    refine ⟨a,b,c,fun t ht hr => ?_⟩
    change reader (n,w,f) (i+d) t = max (leftLim (reader (n,w,f) (i+d)) t + 0)
      (max (leftLim (reader (n,w,f) (i-1+d)) t) (leftLim (reader (n,w,f) (i+1+d)) t))
    rw [e t ht hr,show i - 1 + d = i + d - 1 by ring,show i + 1 + d = i + d + 1 by ring]
  exact (congrFun (congrFun (reader_unique (h.shift d) p) x) t).symm

/-- The evolution commutes with adding a constant. -/
lemma reader_const (h : Regular n w) (f : Profile ℝ) (c : ℝ) (x : ℤ) (t : Time) :
    reader (n,w,fun y => f y + c) x t = reader (n,w,f) x t + c := by
  have g := reader_top h f t x
  refine (reader_top h (fun y => f y + c) t x).unique ⟨?_,?_⟩
  · obtain ⟨p,hp,e⟩ := g.1
    refine ⟨p,hp,?_⟩
    simp only at e ⊢
    rw [← e]
    ring
  · rintro _ ⟨p,hp,rfl⟩
    have := g.2 ⟨p,hp,rfl⟩
    simp only at this ⊢
    linarith

/-- The bond difference at the bond 0, read from the two gradient fields. -/
def zeroRead (r : Time) (q : (ℤ → ℝ × ℝ) × (Counts × Noise)) : ℝ :=
  bondDiff (heightAt q.2.1 q.2.2 (integ fun x => (q.1 x).1) r)
    (heightAt q.2.1 q.2.2 (integ fun x => (q.1 x).2) r) 0

lemma height_measurable {Z : Type*} [MeasurableSpace Z] {n : Z → Counts} {w : Z → Noise}
    {f : Z → Profile ℝ} (hn : Measurable n) (hw : Measurable w) (hf : Measurable f) (r : Time)
    (x : ℤ) : Measurable fun z => heightAt (n z) (w z) (f z) r x :=
  (reader_measurable x r).comp (hn.prodMk (hw.prodMk hf))

lemma bond_measurable {Z : Type*} [MeasurableSpace Z] {n : Z → Counts} {w : Z → Noise}
    {f g : Z → Profile ℝ} (hn : Measurable n) (hw : Measurable w) (hf : Measurable f)
    (hg : Measurable g) (r : Time) (i : ℤ) : Measurable fun z =>
      bondDiff (heightAt (n z) (w z) (f z) r) (heightAt (n z) (w z) (g z) r) i := by
  unfold bondDiff
  exact continuous_abs.measurable.comp
    (((height_measurable hn hw hf r (i+1)).sub (height_measurable hn hw hg r (i+1))).sub
      ((height_measurable hn hw hf r i).sub (height_measurable hn hw hg r i)))

lemma zeroRead_measurable (r : Time) : Measurable (zeroRead r) := by
  have a : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Noise) => fun x => (q.1 x).1 :=
    Measurable.of_eval fun x => measurable_fst.comp ((measurable_pi_apply x).comp measurable_fst)
  have b : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Noise) => fun x => (q.1 x).2 :=
    Measurable.of_eval fun x => measurable_snd.comp ((measurable_pi_apply x).comp measurable_fst)
  exact bond_measurable measurable_snd.fst measurable_snd.snd (integ_measurable.comp a)
    (integ_measurable.comp b) r 0

/-- The bond difference at the bond i, through the shifted fields, clocks and noise. -/
lemma bond_read (h : Regular n w) (p : Pair) (r : Time) (i : ℤ) :
    bondDiff (heightAt n w p.1 r) (heightAt n w p.2 r) i =
      zeroRead r (shift i (gradPair p),(shift i n,shift i w)) := by
  have key (f : Profile ℝ) (k : ℤ) : heightAt (shift i n) (shift i w)
      (integ fun x => grad f (x+i)) r k = heightAt n w f r (k+i) - f i := by
    have e : (integ fun x => grad f (x+i)) = shift i fun x => f x + -f i := by
      have : (fun x => grad f (x+i)) = grad (shift i f) := by
        funext x; simp only [grad, shift]; ring_nf
      rw [this,integ_grad]
      funext x; simp only [shift, zero_add]; ring
    simp only [heightAt]
    rw [e,reader_shift h,reader_const h]
    ring
  have e₁ : (fun x => (shift i (gradPair p) x).1) = fun x => grad p.1 (x+i) := rfl
  have e₂ : (fun x => (shift i (gradPair p) x).2) = fun x => grad p.2 (x+i) := rfl
  unfold zeroRead bondDiff
  simp only
  rw [e₁,e₂,key p.1 (0+1),key p.1 0,key p.2 (0+1),key p.2 0,
    show (0 : ℤ) + 1 + i = i + 1 by ring,zero_add]
  congr 1
  ring

end Reader

section Mean

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {ρ : Measure Pair} [IsProbabilityMeasure ρ]

/-- The bond difference of the two heights at age r. -/
def bondAt (N : S → Counts) (W : S → Noise) (r : Time) (i : ℤ) (z : Pair × S) : ℝ :=
  bondDiff (heightAt (N z.2) (W z.2) z.1.1 r) (heightAt (N z.2) (W z.2) z.1.2 r) i

omit [IsProbabilityMeasure P] in
lemma bondAt_measurable (h : BrownianClocks P N W) (r : Time) (i : ℤ) :
    Measurable (bondAt N W r i) :=
  bond_measurable (h.1.1.comp measurable_snd) (h.2.1.comp measurable_snd) measurable_fst.fst
    measurable_fst.snd r i

omit [IsProbabilityMeasure ρ] in
/-- All bonds have the same mean difference. -/
lemma bondAt_stationary (h : BrownianClocks P N W) (hρ : JointlyStationary ρ) (r : Time) (i : ℤ) :
    ∫⁻ z, ENNReal.ofReal (bondAt N W r i z) ∂ρ.prod P =
      ∫⁻ z, ENNReal.ofReal (bondAt N W r 0 z) ∂ρ.prod P := by
  have hg : Measurable fun q => ENNReal.ofReal (zeroRead r q) :=
    ENNReal.measurable_ofReal.comp (zeroRead_measurable r)
  have key (d : ℤ) : ∫⁻ z, ENNReal.ofReal (bondAt N W r d z) ∂ρ.prod P =
      ∫⁻ q, ENNReal.ofReal (zeroRead r q) ∂(ρ.map gradPair).prod (P.map fun ω => (N ω,W ω)) := by
    have m₁ : Measurable fun p : Pair => shift d (gradPair p) :=
      Measurable.of_eval fun x => (measurable_pi_apply (x+d)).comp gradPair_measurable
    have h' := clocks_shift h d
    have m₂ : Measurable fun ω => (shift d (N ω),shift d (W ω)) := h'.1.1.prodMk h'.2.1
    rw [← (hρ.1 d).map_eq,input_law h h',Measure.map_prod_map _ _ m₁ m₂,
      lintegral_map hg (m₁.prodMap m₂)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
    simp only [bondAt, Prod.map]
    rw [bond_read hz]
  rw [key i,key 0]

lemma windowAt_mean (h : BrownianClocks P N W) (hρ : JointlyStationary ρ) (r : Time) (L : ℕ) :
    ∫⁻ z, ENNReal.ofReal (windowSum L (heightAt (N z.2) (W z.2) z.1.1 r)
        (heightAt (N z.2) (W z.2) z.1.2 r)) ∂ρ.prod P =
      (2 * L : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (bondAt N W r 0 z) ∂ρ.prod P := by
  unfold windowSum
  rw [lintegral_congr fun z => ENNReal.ofReal_sum_of_nonneg fun i _ => bondDiff_nonneg _ _ _]
  change ∫⁻ z, ∑ i ∈ Finset.Ico (-(L:ℤ)) L, ENNReal.ofReal (bondAt N W r i z) ∂ρ.prod P = _
  have m (i : ℤ) : Measurable fun z : Pair × S => ENNReal.ofReal (bondAt N W r i z) :=
    ENNReal.measurable_ofReal.comp (bondAt_measurable h r i)
  rw [lintegral_finsetSum _ fun i _ => m i]
  simp_rw [bondAt_stationary h hρ r]
  rw [Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
  congr 1
  rw [show (L:ℤ) - -(L:ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast]
  push_cast
  ring

/-- **L:power-contraction at fraction zero.** Two jointly stationary profiles on the same clocks
and noise: the mean difference at a bond does not increase with the age. -/
theorem zero_contraction (h : BrownianClocks P N W) (hρ : JointlyStationary ρ) {s t : Time}
    (hst : s ≤ t) : ∫⁻ z, ENNReal.ofReal (bondAt N W t 0 z) ∂ρ.prod P ≤
      ∫⁻ z, ENNReal.ofReal (bondAt N W s 0 z) ∂ρ.prod P := by
  have fin : 4 * pairConst ρ s t < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (pairConst_lt_top hρ s t)
  refine le_of_window fin fun L _ => ?_
  rw [← windowAt_mean h hρ t L,← windowAt_mean h hρ s L]
  have m : Measurable fun z : Pair × S => ENNReal.ofReal
      (windowSum L (heightAt (N z.2) (W z.2) z.1.1 s) (heightAt (N z.2) (W z.2) z.1.2 s)) := by
    unfold windowSum
    exact ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ => bondAt_measurable h s i)
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (windowSum L (heightAt (N z.2) (W z.2) z.1.1 s)
          (heightAt (N z.2) (W z.2) z.1.2 s)) + costE N s t L z) ∂ρ.prod P := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h),
          Measure.quasiMeasurePreserving_snd.ae (search_event h.1)] with z hz hd
        exact window_cost_zero hz hd.2 L hst
    _ = _ + _ := lintegral_add_left m _
    _ ≤ _ := add_le_add le_rfl (cost_mean h.1 hst hρ L)

/-- At age zero the mean difference is at most the two mean gradients. -/
lemma zero_start (h : BrownianClocks P N W) :
    ∫⁻ z, ENNReal.ofReal (bondAt N W 0 0 z) ∂ρ.prod P ≤ bondMean ρ true + bondMean ρ false := by
  have mc (c : Bool) : Measurable fun p : Pair => ENNReal.ofReal |grad (side c p) 0| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable 0).comp (coord_measurable c)))
  have one (c : Bool) : ∫⁻ z : Pair × S, ENNReal.ofReal |grad (side c z.1) 0| ∂ρ.prod P =
      bondMean ρ c :=
    (measurePreserving_fst (μ := ρ) (ν := P)).lintegral_comp (mc c)
  have m : Measurable fun z : Pair × S => ENNReal.ofReal |grad (side true z.1) 0| :=
    (mc true).comp measurable_fst
  rw [← one true,← one false,← lintegral_add_left m]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
  simp only [bondAt]
  rw [heightAt_zero hz,heightAt_zero hz,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [bondDiff, side, grad, ite_true, Bool.false_eq_true, ite_false]
  calc |z.1.1 (0+1) - z.1.2 (0+1) - (z.1.1 0 - z.1.2 0)|
      = |(z.1.1 (0+1) - z.1.1 0) - (z.1.2 (0+1) - z.1.2 0)| := by ring_nf
    _ ≤ _ := abs_sub _ _

end Mean

end TetrominoDeposition.Mix.ZeroRays
