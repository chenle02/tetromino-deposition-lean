/-
Le Chen. Proof of `ZeroTails`, step 3: first moments of the centred score at fraction zero. The mean
size does not depend on the site, grows at most like √(s log s), and at nearby slopes of one affine
piece it is at most twelve times the size at the middle slope.
-/
module

public import TetrominoDeposition.Mix.ZeroRaysTarget
public import TetrominoDeposition.Mix.ZeroTails.Window
public import TetrominoDeposition.Mix.ZeroScore
import TetrominoDeposition.Speed.AssociationProof
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical Cell Frac ZeroScore ZeroRays
open Ages (Diagram)

section Size

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {X Y : S → ℝ}

lemma abs_int (hX : Integrable X P) (c : ℝ) : Integrable (fun ω => |X ω - c|) P :=
  (hX.sub (integrable_const c)).abs

omit [IsProbabilityMeasure P] in
lemma add_int (hX : Integrable X P) (hY : Integrable Y P) : Integrable (fun ω => X ω + Y ω) P :=
  hX.add hY

/-- The mean size about another constant. -/
lemma size_shift (hX : Integrable X P) (c d : ℝ) :
    ∫ ω, |X ω - c| ∂P ≤ ∫ ω, |X ω - d| ∂P + |d - c| := by
  calc _ ≤ ∫ ω, (|X ω - d| + |d - c|) ∂P :=
        integral_mono (abs_int hX c) ((abs_int hX d).add (integrable_const _))
          fun ω => abs_sub_le _ _ _
    _ = _ := by rw [integral_add (abs_int hX d) (integrable_const _)]; simp

end Size

/-- Two centred quantities with E Y ≤ E(Y | X > E X): the first is not larger than the sum. -/
lemma assoc_size {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X Y : S → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (h : P.real {ω | ∫ ω, X ω ∂P < X ω} * (∫ ω, Y ω ∂P) ≤ ∫ ω in {ω | ∫ ω, X ω ∂P < X ω}, Y ω ∂P) :
    ∫ ω, |X ω - ∫ ω, X ω ∂P| ∂P ≤ ∫ ω, |X ω + Y ω - (∫ ω, X ω ∂P + ∫ ω, Y ω ∂P)| ∂P := by
  set p := ∫ ω, X ω ∂P with hp
  set q := ∫ ω, Y ω ∂P with hq
  set A := {ω | p < X ω}
  have hA : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hX.aemeasurable
  have hX' : Integrable (fun ω => X ω - p) P := hX.sub (integrable_const _)
  have hY' : Integrable (fun ω => Y ω - q) P := hY.sub (integrable_const _)
  have zX : ∫ ω, (X ω - p) ∂P = 0 := by rw [integral_sub hX (integrable_const _)]; simp [hp]
  have zY : ∫ ω, (Y ω - q) ∂P = 0 := by rw [integral_sub hY (integrable_const _)]; simp [hq]
  have hYA : 0 ≤ ∫ ω in A, (Y ω - q) ∂P := by
    rw [integral_sub hY.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      smul_eq_mul]
    linarith
  let F : S → ℝ := fun ω => 2 * A.indicator (fun ω => (X ω - p) + (Y ω - q)) ω -
    ((X ω - p) + (Y ω - q))
  have iF : Integrable F P := (((hX'.add hY').indicator₀ hA).const_mul 2).sub (hX'.add hY')
  have e1 : ∫ ω, |X ω - p| ∂P = 2 * ∫ ω in A, (X ω - p) ∂P := by
    have e : (fun ω => |X ω - p|) = fun ω => 2 * A.indicator (fun ω => X ω - p) ω - (X ω - p) := by
      funext ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, abs_of_pos (sub_pos.mpr hω)]; ring
      · rw [indicator_of_notMem hω, abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hω))]; ring
    rw [e, integral_sub ((hX'.indicator₀ hA).const_mul 2) hX', integral_const_mul,
      integral_indicator₀ hA, zX, sub_zero]
  have e2 : ∫ ω, F ω ∂P = 2 * (∫ ω in A, (X ω - p) ∂P + ∫ ω in A, (Y ω - q) ∂P) := by
    have k : Integrable (fun ω => (X ω - p) + (Y ω - q)) P := hX'.add hY'
    have a : ∫ ω, F ω ∂P = ∫ ω, 2 * A.indicator (fun ω => (X ω - p) + (Y ω - q)) ω ∂P -
        ∫ ω, ((X ω - p) + (Y ω - q)) ∂P := integral_sub ((k.indicator₀ hA).const_mul 2) k
    rw [a, integral_const_mul, integral_indicator₀ hA, integral_add hX' hY', zX, zY,
      integral_add hX'.integrableOn hY'.integrableOn]
    ring
  calc _ ≤ ∫ ω, F ω ∂P := by rw [e1, e2]; linarith
    _ ≤ _ := by
      refine integral_mono iF ((hX.add hY).sub (integrable_const _)).abs fun ω => ?_
      have e : X ω + Y ω - (p + q) = (X ω - p) + (Y ω - q) := by ring
      simp only [F, e]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        linarith [le_abs_self (X ω - p + (Y ω - q))]
      · rw [indicator_of_notMem hω]
        linarith [neg_abs_le (X ω - p + (Y ω - q))]

/-- **Two slopes at positive fraction.** -/
lemma pair_size {S : Type*} [MeasurableSpace S] (X : Diagram S) (v w : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |X.score 0 s v y ω - ∫ ω, X.score 0 s v y ω ∂X.law| ∂X.law ≤
      ∫ ω, |X.score 0 s v y ω + X.score 0 s w y ω -
        (∫ ω, X.score 0 s v y ω ∂X.law + ∫ ω, X.score 0 s w y ω ∂X.law)| ∂X.law := by
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  obtain ⟨hV,hW,-⟩ := Speed.scoreAssociation X.α X.pos S X.law X.N X.B X.clocks
    ((v / X.d + w / X.d) / 2) ((v / X.d - w / X.d) / 2) y (X.physical s) 0
  rw [show (v / X.d + w / X.d) / 2 + (v / X.d - w / X.d) / 2 = v / X.d by ring] at hV
  rw [show (v / X.d + w / X.d) / 2 - (v / X.d - w / X.d) / 2 = w / X.d by ring] at hW
  have e (u : ℝ) : X.score 0 s u y = fun ω => X.d *
      scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical s) ω - X.drift * s :=
    funext fun ω => Ages.SpeedInputProof.score_eq X s u y ω
  have iV : Integrable (X.score 0 s v y) X.law := by
    rw [e]; exact (hV.const_mul _).sub (integrable_const _)
  have iW : Integrable (X.score 0 s w y) X.law := by
    rw [e]; exact (hW.const_mul _).sub (integrable_const _)
  refine assoc_size iV iW ?_
  set c := ∫ ω, X.score 0 s v y ω ∂X.law
  have := (Speed.scoreAssociation X.α X.pos S X.law X.N X.B X.clocks
    ((v / X.d + w / X.d) / 2) ((v / X.d - w / X.d) / 2) y (X.physical s)
    ((c + X.drift * s) / X.d)).2.2
  rw [show (v / X.d + w / X.d) / 2 + (v / X.d - w / X.d) / 2 = v / X.d by ring,
    show (v / X.d + w / X.d) / 2 - (v / X.d - w / X.d) / 2 = w / X.d by ring] at this
  have set_eq : {ω | c < X.score 0 s v y ω} = {ω | (c + X.drift * s) / X.d <
      scoreFromZero X.N (marks ∘ X.B) .output (v / X.d) y (X.physical s) ω} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, e, div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith
  rw [set_eq, e w, integral_sub (hW.const_mul _) (integrable_const _),
    integral_sub (hW.const_mul _).integrableOn (integrable_const _).integrableOn,
    integral_const_mul, integral_const_mul, setIntegral_const, integral_const, smul_eq_mul,
    smul_eq_mul, probReal_univ, one_mul]
  have := mul_le_mul_of_nonneg_left this hd.le
  rw [mul_sub, integral_const_mul]
  linarith

/-- The mean size at a site is that at the origin, at positive fraction. -/
lemma site_size {S : Type*} [MeasurableSpace S] (X : Diagram S) (v c : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |X.score 0 s v y ω - c| ∂X.law = ∫ ω, |X.score 0 s v 0 ω - c| ∂X.law := by
  have h := ((same_score (cell_inputs X.clocks) .output (v / X.d) (X.physical s) y).comp
    (show Measurable fun x : ℝ => |X.d * x - X.drift * s - c| by fun_prop)).integral_eq
  simp only [comp_apply] at h
  simpa only [Ages.SpeedInputProof.score_eq] using h

/-! ### Fraction zero -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ}

lemma straight_value (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (s : Time) :
    straight n w v y 0 s = value √((0 : unitInterval) : ℝ) n w v y s := by
  simp [straight, value]

lemma straight_best (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (a t : Time) :
    straight n w v y a t = best n w (fun x => v * ((x : ℝ) - y)) y a t := by
  simp only [straight, best, add_comm]

/-- The score is a largest reward. -/
lemma straight_greatest {n : Counts} (hn : good n) (w : Noise) (v : ℝ) (y : ℤ) (a t : Time) :
    IsGreatest ((fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) ''
      noiseRoutes 0 n w a t y) (straight n w v y a t) := by
  have := (best_greatest hn w (fun x => v * ((x : ℝ) - y)) y a t).2
  rw [← straight_best] at this
  simpa only [add_comm] using this

omit [IsProbabilityMeasure P] in
lemma mix (h : BrownianClocks P N W) : MixNoise ((0 : unitInterval) : ℝ) P N W := brownian_mix h

/-- The good paths. -/
lemma paths_good (h : BrownianClocks P N W) :
    ∀ᵐ ω ∂P, good (N ω) ∧ ∀ i, IsCadlag (W ω i) := by
  filter_upwards [(depth_and_good (N := N) (P := P) h.1).2, (mix h).cadlag] with ω a b
  exact ⟨a,b⟩

lemma straight_int (h : BrownianClocks P N W) (v : ℝ) (y : ℤ) (s : Time) :
    Integrable (fun ω => straight (N ω) (W ω) v y 0 s) P := by
  simpa only [straight_value] using score_int (mix h) v y s

lemma straight_mean (h : BrownianClocks P N W) (v : ℝ) (s : Time) :
    ∫ ω, straight (N ω) (W ω) v 0 0 s ∂P = mixMean 0 v s := by
  simpa only [straight_value] using mean_eq (mix h) v s

lemma growth_two {F : (Fin 2 → ℝ) → ℝ} {c c' : ℝ}
    (hF : ∀ x, |F x| ≤ (|x 0| + |c|) + (|x 0| + |x 1| + |c'|)) (x : Fin 2 → ℝ) :
    |F x| ≤ (3 + |c| + |c'|) * (1 + ‖x‖) ^ 1 := by
  have h₀ := norm_le_pi_norm x 0
  have h₁ := norm_le_pi_norm x 1
  rw [Real.norm_eq_abs] at h₀ h₁
  have := hF x
  rw [pow_one]
  nlinarith [abs_nonneg c, abs_nonneg c', norm_nonneg x, mul_nonneg (abs_nonneg c) (norm_nonneg x),
    mul_nonneg (abs_nonneg c') (norm_nonneg x)]

lemma site_le (h : BrownianClocks P N W) (v c : ℝ) (x y : ℤ) (s : Time) :
    ∫ ω, |straight (N ω) (W ω) v x 0 s - c| ∂P ≤ ∫ ω, |straight (N ω) (W ω) v y 0 s - c| ∂P := by
  have k := transfer (fun _ : Fin 2 => v) ![x,y] s (F := fun x => |x 0 - c| - |x 1 - c|)
    (by fun_prop) (growth_two (c := c) (c' := c) fun x => by
      have a := abs_sub (x 0) c
      have b := abs_sub (x 1) c
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (x 0 - c), abs_nonneg (x 1 - c), abs_nonneg (x 0),
        abs_nonneg c, abs_nonneg (x 1)])
    (R := fun _ => 0) continuous_const (fun S _ X => by
      have i (z : ℤ) : Integrable (fun ω => |X.score 0 s v z ω - c|) X.law :=
        abs_int (Ages.SpeedInputProof.score_int X 0 s v z) c
      change ∫ ω, (|X.score 0 s v x ω - c| - |X.score 0 s v y ω - c|) ∂X.law ≤ 0
      rw [integral_sub (i x) (i y), site_size X v c x, site_size X v c y, sub_self]) (mix h)
  simp only [← straight_value] at k
  change ∫ ω, (|straight (N ω) (W ω) v x 0 s - c| - |straight (N ω) (W ω) v y 0 s - c|) ∂P ≤ 0 at k
  have i (z : ℤ) : Integrable (fun ω => |straight (N ω) (W ω) v z 0 s - c|) P :=
    abs_int (straight_int h v z s) c
  rw [integral_sub (i x) (i y)] at k
  linarith

/-- The mean size about a constant does not depend on the site. -/
theorem site_zero (h : BrownianClocks P N W) (v c : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |straight (N ω) (W ω) v y 0 s - c| ∂P = ∫ ω, |straight (N ω) (W ω) v 0 0 s - c| ∂P :=
  (site_le h v c y 0 s).antisymm (site_le h v c 0 y s)

/-- **Two slopes at fraction zero.** -/
theorem pair_zero (h : BrownianClocks P N W) (v w : ℝ) (s : Time) :
    ∫ ω, |straight (N ω) (W ω) v 0 0 s - mixMean 0 v s| ∂P ≤
      ∫ ω, |straight (N ω) (W ω) v 0 0 s + straight (N ω) (W ω) w 0 0 s -
        (mixMean 0 v s + mixMean 0 w s)| ∂P := by
  set c := mixMean 0 v s with hc
  set c' := mixMean 0 v s + mixMean 0 w s with hc'
  have k := transfer ![v,w] (fun _ => 0) s (F := fun x => |x 0 - c| - |x 0 + x 1 - c'|)
    (by fun_prop) (growth_two (c := c) (c' := c') fun x => by
      have a := abs_sub (x 0) c
      have b := abs_sub (x 0 + x 1) c'
      have d := abs_add_le (x 0) (x 1)
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (x 0 - c), abs_nonneg (x 0 + x 1 - c'),
        abs_nonneg (x 0), abs_nonneg c, abs_nonneg (x 1), abs_nonneg c'])
    (R := fun β => |mixMean β v s - c| + |mixMean β v s + mixMean β w s - c'|)
    (((mean_cont v s).sub continuous_const).abs.add
      (((mean_cont v s).add (mean_cont w s)).sub continuous_const).abs) (fun S _ X => by
      have i (u : ℝ) := Ages.SpeedInputProof.score_int X 0 s u 0
      have q := pair_size X v w 0 s
      have mv : ∫ ω, X.score 0 s v 0 ω ∂X.law = mixMean X.α v s := mean_diagram X v s
      have mw : ∫ ω, X.score 0 s w 0 ω ∂X.law = mixMean X.α w s := mean_diagram X w s
      rw [mv, mw] at q
      set p := mixMean X.α v s
      set p' := mixMean X.α v s + mixMean X.α w s
      change ∫ ω, (|X.score 0 s v 0 ω - c| - |X.score 0 s v 0 ω + X.score 0 s w 0 ω - c'|) ∂X.law ≤
        |p - c| + |p' - c'|
      have a := size_shift (i v) c p
      have b := size_shift (add_int (i v) (i w)) p' c'
      rw [abs_sub_comm c' p'] at b
      rw [integral_sub (abs_int (i v) c) (abs_int (add_int (i v) (i w)) c')]
      linarith) (mix h)
  simp only [← straight_value] at k
  change ∫ ω, (|straight (N ω) (W ω) v 0 0 s - c| -
    |straight (N ω) (W ω) v 0 0 s + straight (N ω) (W ω) w 0 0 s - c'|) ∂P ≤
      |mixMean 0 v s - c| + |mixMean 0 v s + mixMean 0 w s - c'| at k
  rw [integral_sub (abs_int (straight_int h v 0 s) c)
    (abs_int (add_int (straight_int h v 0 s) (straight_int h w 0 s)) c'),
    ← hc, ← hc', sub_self, sub_self, abs_zero, add_zero] at k
  linarith

lemma straight_convex {n : Counts} (hn : good n) (w : Noise) (b θ : ℝ) (y : ℤ) (a t : Time) :
    2 * straight n w b y a t ≤ straight n w (b + θ) y a t + straight n w (b - θ) y a t := by
  obtain ⟨p,hp,e⟩ := (straight_greatest hn w b y a t).1
  have h1 := (straight_greatest hn w (b+θ) y a t).2 (mem_image_of_mem _ hp)
  have h2 := (straight_greatest hn w (b-θ) y a t).2 (mem_image_of_mem _ hp)
  dsimp only at e h1 h2
  linarith

/-- **Nearby slopes.** On an affine piece the mean size at the slope b+θ, at any site, is at most
twelve times the one at the slope b. -/
theorem near_size (h : BrownianClocks P N W) (hg : IsSpeed 0 g) {b θ ν : ℝ}
    (plus : g (b + θ) = g b + ν * θ) (minus : g (b - θ) = g b - ν * θ) (y : ℤ) (s : Time) :
    ∫ ω, |straight (N ω) (W ω) (b + θ) y 0 s - s * g (b + θ)| ∂P ≤
      12 * ∫ ω, |straight (N ω) (W ω) b 0 0 s - s * g b| ∂P := by
  rw [site_zero h]
  obtain ⟨C,-,bias⟩ := mean_bias (|b| + |θ|) (by positivity)
  have hp := (bias 0 g hg (b + θ) (abs_add_le _ _)).1 s
  have hm := (bias 0 g hg (b - θ) (abs_sub _ _)).1 s
  have pair := pair_zero h (b + θ) (b - θ) s
  set X := fun ω => straight (N ω) (W ω) (b + θ) 0 0 s
  set Y := fun ω => straight (N ω) (W ω) (b - θ) 0 0 s
  set Z := fun ω => straight (N ω) (W ω) b 0 0 s - s * g b
  have iX : Integrable X P := straight_int h _ _ _
  have iY : Integrable Y P := straight_int h _ _ _
  have iZ : Integrable Z P := (straight_int h _ _ _).sub (integrable_const _)
  have mX : ∫ ω, X ω ∂P = mixMean 0 (b + θ) s := straight_mean h _ _
  have mY : ∫ ω, Y ω ∂P = mixMean 0 (b - θ) s := straight_mean h _ _
  set p := mixMean 0 (b + θ) s
  set q := mixMean 0 (b - θ) s
  set k := 2 * (s * g b)
  have hk : s * g (b + θ) + s * g (b - θ) = k := by rw [plus, minus]; ring
  have iR : Integrable (fun ω => X ω + Y ω - k) P := (add_int iX iY).sub (integrable_const _)
  have mR : ∫ ω, (X ω + Y ω - k) ∂P = p + q - k := by
    rw [integral_sub (add_int iX iY) (integrable_const _), integral_add iX iY, mX, mY]; simp
  have low : ∀ᵐ ω ∂P, |X ω + Y ω - k| ≤ (X ω + Y ω - k) + 4 * |Z ω| := by
    filter_upwards [paths_good h] with ω hω
    have c := straight_convex hω.1 (W ω) b θ 0 0 s
    have : 2 * Z ω ≤ X ω + Y ω - k := by simp only [Z, X, Y, k]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Z ω), abs_nonneg (Z ω)]
  have size : ∫ ω, |X ω + Y ω - k| ∂P ≤ (p + q - k) + 4 * ∫ ω, |Z ω| ∂P := by
    calc _ ≤ ∫ ω, ((X ω + Y ω - k) + 4 * |Z ω|) ∂P :=
          integral_mono_ae iR.abs (iR.add (iZ.abs.const_mul 4)) low
      _ = _ := by rw [integral_add iR (iZ.abs.const_mul 4), mR, integral_const_mul]
  have mean_abs : |p + q - k| ≤ ∫ ω, |X ω + Y ω - k| ∂P := by
    rw [← mR]; exact abs_integral_le_integral_abs
  have a := size_shift (add_int iX iY) (p + q) k
  rw [abs_sub_comm k] at a
  have c := size_shift iX (s * g (b + θ)) p
  have d : |p - s * g (b + θ)| ≤ |p + q - k| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have e : |p + q - k| = -(p + q - k) := abs_of_nonpos (by linarith)
  have f : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  change ∫ ω, |X ω - s * g (b + θ)| ∂P ≤ 12 * ∫ ω, |Z ω| ∂P
  linarith

/-- The speed is not negative. -/
lemma speed_nonneg (hg : IsSpeed 0 g) (v : ℝ) : 0 ≤ g v := by
  have h0 : Tendsto (fun s : Time => mixMean 0 v 0 / (s : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine le_of_tendsto_of_tendsto' h0 (hg v) fun s => ?_
  exact div_le_div_of_nonneg_right
    (by linarith [(mean_step |v| (abs_nonneg v) 0 le_rfl (show (0 : Time) ≤ s from bot_le)).1]) s.2

/-- **The growth of the mean size**, at bounded slopes, with one constant for all realizations. -/
theorem size_bound (U : ℝ) (hU : 0 ≤ U) : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (W : Ω → Noise), BrownianClocks P N W → ∀ g, IsSpeed 0 g →
      ∀ v, |v| ≤ U → ∀ (y : ℤ) (s : Time) (σ : ℝ), 1 ≤ σ → s ≤ σ →
        ∫ ω, |straight (N ω) (W ω) v y 0 s - s * g v| ∂P ≤ C * √(σ * Real.log (2 + σ)) := by
  obtain ⟨C,hC,bias⟩ := mean_bias U hU
  set D := stickyGain U with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 2 * (4 * (Real.exp 1 + 1) + U) := by positivity
    rw [hD, stickyGain]; linarith
  set e := Real.exp (1 + D ^ 2)
  refine ⟨4 * D * e + C + D,by positivity,?_⟩
  intro Ω _ P _ N W h g hg v hv y s σ hσ hs
  rw [site_zero h]
  have hlog : 1 ≤ Real.log (2 + σ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set r := √(σ * Real.log (2 + σ))
  have hσr : √σ ≤ r := Real.sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) hlog)
  have hr1 : 1 ≤ √σ := Real.one_le_sqrt.mpr hσ
  set X := fun ω => straight (N ω) (W ω) v 0 0 s
  have iX : Integrable X P := straight_int h _ _ _
  set m := mixMean 0 v s
  -- the size about the mean
  set θ := 1 / (2 * D * √σ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθD : |θ| ≤ 1 / (2 * D) := by
    rw [abs_of_pos hθ0]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hr1)
  have exp_le : Real.exp ((1 + D ^ 2) * θ ^ 2 * s) ≤ e := by
    refine Real.exp_le_exp.mpr ?_
    have : θ ^ 2 * s ≤ 1 := by
      calc θ ^ 2 * s ≤ θ ^ 2 * σ := by gcongr
        _ = 1 / (4 * D ^ 2) := by
          rw [hθ, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
          field_simp; norm_num
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    calc _ = (1 + D ^ 2) * (θ ^ 2 * s) := by ring
      _ ≤ (1 + D ^ 2) * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨i1,b1⟩ := exp_mean U hU (mix h) hv 0 s hθD
  obtain ⟨i2,b2⟩ := exp_mean U hU (mix h) hv 0 s (θ := -θ) (by rwa [abs_neg])
  simp only [← straight_value] at i1 b1 i2 b2
  rw [neg_sq] at b2
  have about : ∫ ω, |X ω - m| ∂P ≤ 4 * D * e * √σ := by
    calc _ ≤ ∫ ω, (Real.exp (θ * (X ω - m)) + Real.exp (-θ * (X ω - m))) / θ ∂P := by
          refine integral_mono (abs_int iX m) ((i1.add i2).div_const _)
            fun ω => ?_
          rw [le_div_iff₀ hθ0]
          have a := Real.add_one_le_exp (θ * (X ω - m))
          have b := Real.add_one_le_exp (-θ * (X ω - m))
          have c := Real.exp_pos (θ * (X ω - m))
          have d := Real.exp_pos (-θ * (X ω - m))
          rcases abs_cases (X ω - m) with ⟨k,-⟩ | ⟨k,-⟩ <;> rw [k] <;> linarith
      _ ≤ (e + e) / θ := by
          rw [integral_div, integral_add i1 i2]
          gcongr
          · exact b1.trans exp_le
          · exact b2.trans exp_le
      _ = _ := by rw [hθ]; field_simp; ring
  -- the bias
  obtain ⟨bu,bl⟩ := bias 0 g hg v hv
  have low : s * g v - m ≤ (C + D) * r := by
    have hr : 1 ≤ r := hr1.trans hσr
    rcases le_total 1 s with h1 | h1
    · refine (bl s h1).trans ?_
      have h1' : (1 : ℝ) ≤ s := h1
      have : √(s * Real.log (2 + s)) ≤ r := by
        refine Real.sqrt_le_sqrt (mul_le_mul hs (Real.log_le_log (by linarith) (by linarith))
          (Real.log_nonneg (by linarith)) (by linarith))
      nlinarith [Real.sqrt_nonneg (s * Real.log (2 + s))]
    · have a := bl 1 le_rfl
      have b := (mean_step U hU 0 hv h1).2
      have c := speed_nonneg hg v
      have h1' : (s : ℝ) ≤ 1 := h1
      have d : √((1 : Time) * Real.log (2 + (1 : Time))) ≤ r := by
        refine Real.sqrt_le_sqrt (mul_le_mul (by simpa using hσ)
          (Real.log_le_log (by simp; norm_num) (by simpa using hσ))
          (Real.log_nonneg (by norm_num)) (by linarith))
      have a' : mixMean 0 v 1 ≥ g v - C * r := by
        have := mul_le_mul_of_nonneg_left d hC.le
        simp only [NNReal.coe_one, one_mul] at a this ⊢
        linarith
      have b' : D * ((1 : Time) - s) ≤ D * r := by
        gcongr; simp only [NNReal.coe_one]; linarith [s.coe_nonneg]
      have : s * g v ≤ g v := mul_le_of_le_one_left c h1'
      change _ - mixMean 0 v s ≤ _
      linarith
  calc ∫ ω, |X ω - s * g v| ∂P ≤ ∫ ω, |X ω - m| ∂P + (s * g v - m) := by
        have := size_shift iX (s * g v) m
        rwa [abs_of_nonpos (by linarith [bu s] : m - s * g v ≤ 0), neg_sub] at this
    _ ≤ 4 * D * e * r + (C + D) * r :=
        add_le_add (about.trans (by gcongr)) low
    _ = _ := by ring

end TetrominoDeposition.Mix.ZeroTails
