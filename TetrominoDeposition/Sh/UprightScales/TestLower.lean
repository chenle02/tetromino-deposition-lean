/-
Le Chen. I4a, following SQ1 Q4b. Flat shortfall from a box tail, Chapter 20. Adapted for
the anchor field from this project's Ages modules, PickedPrefix, RiseCover, RiseTail,
LowPrefix, LowPrefixBound, LowPrefixChoice, LowStopReads, LowStopCut, LowStop, LowIterStep,
LowIterPrefix, LowIter, TailUnits. Adapted from Sh/Scales/TestLower.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestRestart
public import TetrominoDeposition.Ages.TailUnits
public import TetrominoDeposition.Ages.RiseTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (GridStep gridStep_prev gridStep_mesh suffixGrid suffixGrid_bounds
  zero_mem_suffixGrid end_mem_suffixGrid firstOn firstOn_cover firstOn_disjoint
  shiftBox shiftBox_cover shiftBox_diameter shiftBox_penalty crossSum cross_series_rate
  stop_sum stop_compare)

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {A D : Set Ω} {R L : ℤ → Set Ω} {t ε : ℝ}

/-- Order the possible sites once and select the first legal one.
The event D need not be read by either side of the cut alone. -/
lemma picked_prefix (h : LineInput.{v}) (ha : X.Reads (X.future t) A)
    (hr : ∀ i, X.Reads (X.future t) (R i))
    (hl : ∀ i, X.Reads (X.past t) (L i))
    (hc : ∀ᵐ ω ∂X.law, ω ∈ A → ∃ i, ω ∈ R i)
    (hd : ∀ᵐ ω ∂X.law, ω ∈ A → ω ∈ D → ∀ i, ω ∈ R i → ω ∈ L i)
    (hp : ∀ i, X.law.real (L i) ≤ ε) :
    X.law.real (A ∩ D) ≤ ε * X.law.real A := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℤ
  let S := fun n => A ∩ R (f n)
  let T := disjointed S
  have hm : ∀ n, X.Reads (X.future t) (T n) :=
    reads_disjointed fun n => ha.inter (hr (f n))
  have he : (⋃ n, T n) =ᵐ[X.law] A := by
    unfold T
    rw [iUnion_disjointed]
    filter_upwards [hc] with ω hω
    rw [mem_iUnion]
    refine ⟨fun ⟨_,h'⟩ => h'.1,fun h' => ?_⟩
    obtain ⟨i,hi⟩ := hω h'
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,h',hi⟩
  obtain ⟨_,hy,hi⟩ := X.clock_cut h t
  have hs := real_partition (disjoint_disjointed S) (fun n => (hm n).nullSet hy)
  have he' : X.law.real (⋃ n, T n) = X.law.real A :=
    congrArg ENNReal.toReal (measure_congr he)
  change HasSum (fun n => X.law.real (T n)) (X.law.real (⋃ n, T n)) at hs
  rw [he'] at hs
  refine real_cover (A := fun n => L (f n) ∩ T n) ?_ ?_ (hs.mul_left ε)
  · filter_upwards [he,hd] with ω hω hD h'
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hω.mpr h'.1)
    exact ⟨n,hD h'.1 h'.2 _ (disjointed_subset S n hn).2,hn⟩
  · intro n
    rw [(hl (f n)).indep (hm n) hi]
    exact mul_le_mul_of_nonneg_right (hp _) measureReal_nonneg

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {b : ℝ} {y : ℤ}

/-- Round the real left endpoint of each subinterval up to the next site.
The last interval includes the far endpoint even for exact multiples. -/
lemma score_le_rise (X : Diagram Ω) (u r : ℝ) (hy : |(y:ℝ)| ≤ b) (ω : Ω) :
    X.score 0 r u y ω - r * X.speed u ≤ X.rise u r b ω := by
  have hf : {z : ℤ | |(z:ℝ)| ≤ b}.Finite := by
    refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
    intro z hz
    have h := abs_le.mp ((show |(z:ℝ)| ≤ b from hz).trans (Int.le_ceil b))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact (le_max_left _ _).trans (le_csSup (hf.image _).bddAbove ⟨y,hy,rfl⟩)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
  {η u r l H N p : ℝ}

lemma rise_tail (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hN : 0 < N) (a : ℝ) (x : ℤ) :
    X.law.real {ω | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
      r * X.speed u + N*H/2 < X.score a r u (z+x) ω} ≤ 4/N^2 := by
  let E := {S : ℝ → ℝ → ℤ → ℝ | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
    r * X.speed u + N*H/2 < S r u z}
  have hm : MeasurableSet E := by
    simp only [E, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const measurable_id.eval.eval.eval)
  have he := (X.score_field_law h a x).measure_mem_eq hm
  change X.law.real ((fun ω (p w : ℝ) (z : ℤ) => X.score a p w (z+x) ω) ⁻¹' E) ≤ _
  rw [measureReal_def, he, ← measureReal_def]
  have htail : X.law.real {ω | (N*H/2)^2 ≤ (X.rise u r (H/l) ω)^2} ≤ 4/N^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N*H/2)^2)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ht.2.1 _).trans (ht.2.2.1.trans_eq ?_)
    field_simp
    norm_num
  refine (measureReal_mono ?_).trans htail
  rintro ω ⟨z,hz,he'⟩
  exact pow_le_pow_left₀ (by positivity : 0 ≤ N*H/2)
    (le_trans (by linarith only [he']) (X.score_le_rise u r hz ω)) 2

/-- This single endpoint estimate holds at every fixed duration in the test. -/
lemma shortfall_tail (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hN : 0 < N) (hp : p ∈ Icc 0 r) (a : ℝ) (y : ℤ) :
    X.law.real {ω | X.score a p u y ω < p * X.speed u - N*H/2} ≤ 2/N := by
  let F := fun t : ℝ => |t - p * X.speed u|
  have hm : Measurable F := continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  have he := ((X.score_law h a p u y).comp hm).integral_eq
  have hi : Integrable (F ∘ X.score a p u y) X.law :=
    ((X.score_integrable h a p u y).sub (integrable_const _)).abs
  have htail : X.law.real {ω | N*H/2 ≤ F (X.score a p u y ω)} ≤ 2/N := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < N*H/2)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hi _).trans (he.le.trans ((ht.1 p hp).trans_eq ?_))
    field_simp
  refine (measureReal_mono ?_).trans htail
  intro ω hω
  change X.score a p u y ω < p * X.speed u - N*H/2 at hω
  exact le_trans (by linarith only [hω]) (neg_le_abs (X.score a p u y ω - p * X.speed u))

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {Y : Ω → AnchorField} {a s : ℝ}

def prefixHigh (X : Diagram Ω) (a s u l B A d : ℝ) : Set Ω :=
  {ω | ∃ x : ℤ, A*B/4 + l/8 * |(x:ℝ)-d| < X.score a s u x ω - s*X.speed u}

lemma prefixHigh_reads (hs : X.Sees Y a s) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ s)
    (u l B A d : ℝ) : X.Reads Y (X.prefixHigh a s u l B A d) := by
  unfold prefixHigh
  refine reads_exists fun x => hs.score hk ha ht u x
    (fun b => A*B/4 + l/8 * |(x:ℝ)-d| < b - s*X.speed u) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a s u r l ξ B A d : ℝ}

/-- The box containing x gives a lower bound on the penalty in prefixHigh. -/
lemma prefix_box_cost {x j : ℤ} (hl : 0 < l) (hB : 0 < B)
    (hx : x ∈ shiftBox {0} (B/l) d j) (A : ℝ) :
    (1/4) * (A-1/2 + |(j:ℝ)| / 2) * B ≤ A*B/4 + l/8 * |(x:ℝ)-d| := by
  have hf : ∀ i ∈ ({0} : Finset ℤ), ∀ k ∈ ({0} : Finset ℤ), (i:ℝ)-k ≤ B/l := by
    simpa using (div_pos hB hl).le
  have hp := mul_le_mul_of_nonneg_right (shiftBox_penalty hf hx (Finset.mem_singleton_self 0))
    hl.le
  rw [mul_assoc, div_mul_cancel₀ _ hl.ne', Int.cast_zero, sub_zero] at hp
  linarith only [hp]

lemma prefixHigh_cover (hk : X.KernelInput) (hl : 0 < l) (hB : 0 < B) (hs : 0 ≤ s)
    (a u ξ A d : ℝ) : ∀ᵐ ω ∂X.law, ω ∈ X.prefixHigh a s u l B A d →
      ∃ j : ℤ, ω ∈ X.boxEvent (a+s) u l ξ B ((1/4) * (A-1/2 + |(j:ℝ)| / 2)) s
        (shiftBox {0} (B/l) d j) := by
  filter_upwards [hk.1] with ω hω
  rintro ⟨x, hx⟩
  obtain ⟨j, hj⟩ := shiftBox_cover {0} (div_pos hB hl) d x
  obtain ⟨i, hi⟩ := score_winner hω.1 hω.2 a s u x
  refine ⟨j, s, ⟨hs, le_rfl⟩, x, hj, i, X.score a s u x ω, ?_, ?_⟩
  · rwa [add_sub_cancel_right]
  · exact ((prefix_box_cost hl hB hj A).trans_lt hx).trans_le
      (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (abs_nonneg _)))

/-- The estimate is uniform in the location d and in the prefix duration. -/
lemma prefixHigh_bound (hk : X.KernelInput) (hl : 0 < l) (hB : 0 < B)
    (ht : X.BoxTail u r l ξ B) (ha : 0 ≤ a) (hs : s ∈ Icc 0 r) (A d : ℝ) :
    X.law.real (X.prefixHigh a s u l B A d) ≤
      Real.exp 6 * Real.exp (-((1/4)*A)) * Real.exp ((1/4)*(1/2)) * crossSum (1/4) := by
  let E (j : ℤ) := X.boxEvent (a+s) u l ξ B ((1/4) * (A-1/2 + |(j:ℝ)| / 2)) s
    (shiftBox {0} (B/l) d j)
  have he (j : ℤ) : X.law.real (E j) ≤ Real.exp 6 *
      Real.exp (-((1/4) * (A-1/2 + |(j:ℝ)| / 2))) :=
    ht (a+s) s hs (le_add_of_nonneg_left ha) _ _ (shiftBox_diameter {0} (B/l) d j)
  obtain ⟨hts, hsum⟩ := cross_series_rate (k := 1/4) (a := 1/2) (z := A)
    (S := fun j => X.law.real (E j)) (by norm_num) (Real.exp_pos 6).le le_rfl
    (fun _ => measureReal_nonneg) he
  exact (real_cover (A := E) (prefixHigh_cover hk hl hB hs.1 a u ξ A d)
    (fun _ => le_rfl) hts.hasSum).trans hsum

end

section

lemma prefix_decay {M t : ℝ} (ht : 32*M ≤ t) : M * Real.exp (-t) ≤ 1/32 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [ht, Real.add_one_le_exp t]

/-- The threshold is absolute, before choosing the law, the horizon or
the point about which the destination boxes are shifted. -/
lemma low_prefix_choice :
    ∃ A : ℝ, 128 ≤ A ∧ Real.exp 6 * Real.exp (-A) ≤ 1/32 ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {u r l ξ B : ℝ},
        X.KernelInput → 0 < l → 0 < B → X.BoxTail u r l ξ B →
        ∀ a : ℝ, 0 ≤ a → ∀ s ∈ Icc 0 r, ∀ d : ℝ,
          X.law.real (X.prefixHigh a s u l B A d) ≤ 1/32 := by
  let M := Real.exp 6 * Real.exp ((1/4)*(1/2)) * crossSum (1/4)
  let A := max 128 (max (32 * Real.exp 6) (128*M))
  have h₁ : 32 * Real.exp 6 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 128 * M ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, le_max_left _ _, prefix_decay h₁, ?_⟩
  intro Ω _ X u r l ξ B hk hl hB ht a ha s hs d
  apply (prefixHigh_bound hk hl hB ht ha hs A d).trans
  have h : M * Real.exp (-((1/4)*A)) ≤ 1/32 :=
    prefix_decay (by linarith only [h₂])
  apply le_trans _ h
  exact le_of_eq (by unfold M; ring)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → AnchorField}
  {e p : ℝ} {G : Finset ℝ}

lemma lowAt_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (u B : ℝ) (y : ℤ) : X.Reads Y (X.lowAt e u B y p) := by
  have ht := hs.score hk (sub_nonneg.mpr hp.2) hp.1 u y
    (fun b => -B ≤ b - p*X.speed u)
    (fun _ _ h h' => h'.trans (sub_le_sub h le_rfl))
  refine ht.compl.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [lowAt,mem_ofPred_eq,mem_compl_iff,not_le]

lemma firstLow_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (u B : ℝ) (y : ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.lowAt e u B y q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  exact lowAt_reads (X.future_sees h hk ht hle q) hk (hg q q.property) u B y

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {e s p u l ξ A B : ℝ} {y : ℤ} {T : Set Ω}

/-- The first stop sees only the suffix. The exceptional prefix is tested
at its deterministic centre for that stop. -/
lemma missed_low (h : LineInput.{v}) (hk : X.KernelInput)
    (he : s ≤ e) (hp : p ∈ Icc 0 s)
    (ht : X.Reads (X.future (e-p)) T) (hs : T ⊆ X.lowAt e u (A*B) y p)
    (hpre : X.law.real (X.prefixHigh (e-s) (s-p) u l B A (y+ξ*p)) ≤ 1/32) :
    X.law.real (T ∩ (X.lowAt e u (A*B/4) y s ∪ X.boxEvent e u l ξ B A s {y})ᶜ) ≤
      1/32 * X.law.real T := by
  have ha := sub_nonneg.mpr he
  have hl := sub_nonneg.mpr hp.2
  have hv := X.past_sees h ha hl (show e-s+(s-p) ≤ e-p by linarith)
  have hr := prefixHigh_reads hv hk ha hl u l B A (y+ξ*p)
  refine le_trans ?_ ((hr.indep ht (X.clock_cut h _).2.2).le.trans
    (mul_le_mul_of_nonneg_right hpre measureReal_nonneg))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hT
  refine ⟨?_,hT.1⟩
  obtain ⟨x,q,hq,heq⟩ := score_cut hω.1 hω.2 ha hl hp.1 u y
  rw [show e-s+(s-p) = e-p by linarith] at hq
  rw [sub_add_cancel] at heq
  have hlow : X.score (e-p) p u y ω - p*X.speed u < -(A*B) := hs hT.1
  have hfull : -(A*B/4) ≤ X.score (e-s) s u y ω - s*X.speed u :=
    le_of_not_gt fun hg => hT.2 (Or.inl hg)
  have hpen : q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p| ≤ A*B :=
    le_of_not_gt fun hg => hT.2 (Or.inr ⟨p,hp,y,Finset.mem_singleton_self _,x,q,hq,hg⟩)
  refine ⟨x,?_⟩
  rw [← sub_sub]
  linarith only [hfull,hpen,hlow,hq.le_score hω.1 hω.2,heq]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {η u r l H ξ A B : ℝ}

lemma low_bound (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt η u r l H)
    (hH : 0 < H) (hl : 0 < l) (hB : H ≤ B) (hb : X.BoxTail u r l ξ B)
    (hA : 128 ≤ A) (hexp : Real.exp 6 * Real.exp (-A) ≤ 1/32)
    (hpre : ∀ a : ℝ, 0 ≤ a → ∀ s ∈ Icc 0 r, ∀ d : ℝ,
      X.law.real (X.prefixHigh a s u l B A d) ≤ 1/32) :
    X.LowBound u r (A*B) := by
  intro e s hs he G hg y
  let E := fun p : G => X.lowAt e u (A*B) y p
  let D := X.lowAt e u (A*B/4) y s ∪ X.boxEvent e u l ξ B A s {y}
  have hge (p) (hp : p ∈ G) : p ∈ Icc (0:ℝ) e :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans he⟩
  have hm (p : G) : X.Reads (X.future (e-p)) (firstOn E p) :=
    firstLow_reads h hk hge u (A*B) y p
  have hn (p : G) := (hm p).nullSet (X.clock_cut h _).2.1
  have hc (p : G) :
      X.law.real (firstOn E p ∩ Dᶜ) ≤ 1/32 * X.law.real (firstOn E p) := by
    have hp := hg p p.property
    exact missed_low h hk he hp (hm p) (fun _ h' => h'.1)
      (hpre _ (sub_nonneg.mpr he) _
        ⟨sub_nonneg.mpr hp.2,(sub_le_self _ hp.1).trans hs.2⟩ _)
  have hd := stop_compare hn hc
  have hbox : X.law.real (X.boxEvent e u l ξ B A s {y}) ≤ 1/32 := by
    refine (hb e s hs he A {y} ?_).trans hexp
    simp only [Finset.mem_singleton,forall_eq,sub_self]
    exact div_nonneg (hH.le.trans hB) hl.le
  have hlow : X.law.real (X.lowAt e u (A*B/4) y s) ≤ 2/64 := by
    refine (measureReal_mono ?_).trans
      (X.shortfall_tail h ht hH (by norm_num : (0:ℝ) < 64) hs (e-s) y)
    intro ω hω
    change X.score (e-s) s u y ω - s*X.speed u < -(A*B/4) at hω
    change X.score (e-s) s u y ω < s*X.speed u - 64*H/2
    linarith only [hω,hB,mul_le_mul_of_nonneg_right hA (hH.le.trans hB)]
  have hD : X.law.real D ≤ 2/64 + 1/32 :=
    (measureReal_union_le _ _).trans (add_le_add hlow hbox)
  change X.law.real (⋃ p, E p) ≤ 1/4
  linarith only [hd,hD]

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {p q e s u K : ℝ} {y : ℤ} {G : Finset ℝ}

/-- Prepend a nonnegative physical stay at a winning start. The only
possible fall comes from the deterministic centring. -/
lemma low_step_le (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hp : 0 ≤ p) (hpq : p ≤ q) (he : q ≤ e) (u : ℝ) (y : ℤ) :
    X.score (e-p) p u y ω - p*X.speed u - (q-p)*(X.speed u) ≤
      X.score (e-q) q u y ω - q*X.speed u := by
  obtain ⟨x,hx⟩ := score_winner hn hd (e-p) p u y
  have hs : 0 ≤ X.score (e-q) (q-p) u x ω :=
    ((scoreMaxima (3/4) (by constructor <;> norm_num) _ hn full x (X.slab (e-q) (q-p)) u).2 hd .output).2.1
  linarith only [hs,hx.extend_suffix hn hd hp hpq he]

lemma low_fine_grid (X : Diagram Ω) (hs : 0 ≤ s) (hK : 0 < K) (u : ℝ) :
    ∃ G : Finset ℝ, 0 ∈ G ∧ s ∈ G ∧ (∀ p ∈ G, p ∈ Icc 0 s) ∧
      ∀ p q, GridStep G p q → (q-p)*(X.speed u) ≤ K := by
  have hv := add_pos_of_nonneg_of_pos (abs_nonneg (X.speed u)) zero_lt_one
  obtain ⟨m,hm⟩ := (gridStep_mesh hs (div_pos hK hv)).exists
  refine ⟨suffixGrid s m,zero_mem_suffixGrid _ _,end_mem_suffixGrid _ _,
    fun _ hp => suffixGrid_bounds hs hp,?_⟩
  intro p q hpq
  have hb := (le_abs_self (X.speed u)).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hpq.le)).trans
    ((lt_div_iff₀ hv).mp (hm p q hpq)).le

lemma low_first_lower (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hK : 0 < K) (h₀ : 0 ∈ G) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (hf : ∀ s t, GridStep G s t → (t-s)*(X.speed u) ≤ K) (p : G)
    (hl : ω ∈ firstOn (fun t : G => X.lowAt e u K y t) p) :
    -(2*K) ≤ X.score (e-p) p u y ω - p*X.speed u := by
  obtain ⟨hp,he⟩ := hG p p.property
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz,score_instant hn hd,zero_mul,sub_zero]
    linarith only [hK]
  obtain ⟨s,hsp,hs⟩ := gridStep_prev h₀ p.property hpos
  have hc : -K ≤ X.score (e-s) s u y ω - s*X.speed u :=
    le_of_not_gt (hl.2 ⟨s,hs.left⟩ hsp)
  linarith only [hc,hf s p hs,low_step_le hn hd (hG s hs.left).1 hs.le he u y]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {p s e u M K ε : ℝ} {y : ℤ} {A : Set Ω}

/-- A full shortfall larger than M + 2K forces a prefix shortfall larger
than M at every site carrying at least the stopped reward threshold. -/
lemma low_iter_prefix (h : LineInput.{v}) (hk : X.KernelInput)
    (hp : p ∈ Icc 0 s) (he : s ≤ e) (ha : X.Reads (X.future (e-p)) A)
    (hs : ∀ᵐ ω ∂X.law, ω ∈ A → -(2*K) ≤ X.score (e-p) p u y ω - p*X.speed u)
    (hi : ∀ x, X.law.real (X.lowAt (e-p) u M x (s-p)) ≤ ε) :
    X.law.real (A ∩ X.lowAt e u (M+2*K) y s) ≤ ε * X.law.real A := by
  let R := fun x : ℤ => {ω | ∃ b, X.HasScore (e-p) p u x y ω b ∧ -(2*K) ≤ b - p*X.speed u}
  let L := fun x : ℤ => X.lowAt (e-p) u M x (s-p)
  have hr (x : ℤ) : X.Reads (X.future (e-p)) (R x) := by
    have ht := sub_nonneg.mpr (hp.2.trans he)
    exact (X.future_sees h hk ht le_rfl p).test hk ht hp.1 u x y
      (fun b => -(2*K) ≤ b - p*X.speed u)
  have hl (x : ℤ) : X.Reads (X.past (e-p)) (L x) := by
    have ht : s-p ∈ Icc 0 (e-p) := ⟨sub_nonneg.mpr hp.2,sub_le_sub he le_rfl⟩
    exact lowAt_reads (X.past_sees h (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel (e-p) (s-p)).le) hk ht u M x
  refine picked_prefix h ha hr hl ?_ ?_ hi
  · filter_upwards [hk.1,hs] with ω hω hstop hA
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 (e-p) p u y
    exact ⟨x,_,hx,hstop hA⟩
  · filter_upwards [hk.1] with ω hω _ hD x hx
    obtain ⟨b,hb,hb'⟩ := hx
    change X.score (e-s) s u y ω - s*X.speed u < -(M+2*K) at hD
    change X.score (e-p-(s-p)) (s-p) u x ω - (s-p)*X.speed u < -M
    rw [show e-p-(s-p) = e-s by ring]
    linarith only [hD,hb',hb.extend_suffix hω.1 hω.2 hp.1 hp.2 he]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r K M ε : ℝ}

lemma low_iter_step (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.LowBound u r K) (hK : 0 < K) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hi : ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ y : ℤ, X.law.real (X.lowAt e u M y s) ≤ ε)
    (e s : ℝ) (hs : s ∈ Icc 0 r) (he : s ≤ e) (y : ℤ) :
    X.law.real (X.lowAt e u (M+2*K) y s) ≤ ε * (1/4) := by
  obtain ⟨G,h₀,hsG,hg,hf⟩ := X.low_fine_grid hs.1 hK u
  let A := fun p : G => X.lowAt e u K y p
  let D := X.lowAt e u (M+2*K) y s
  have hG (p : ℝ) (hp : p ∈ G) : p ∈ Icc 0 e :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans he⟩
  have ha (p : G) : X.Reads (X.future (e-p)) (firstOn A p) :=
    firstLow_reads h hk hG u K y p
  have hm (p : G) := (ha p).nullSet (X.clock_cut h _).2.1
  have hd : ∀ᵐ ω ∂X.law, ω ∈ D → ∃ p, ω ∈ firstOn A p := by
    refine Eventually.of_forall fun ω hω => mem_iUnion.mp ?_
    rw [firstOn_cover]
    refine mem_iUnion.mpr ⟨⟨s,hsG⟩,?_⟩
    change X.score (e-s) s u y ω - s*X.speed u < -(M+2*K) at hω
    change X.score (e-s) s u y ω - s*X.speed u < -K
    linarith only [hω,hM,hK]
  have hp (p : G) : X.law.real (firstOn A p ∩ D) ≤ ε * X.law.real (firstOn A p) := by
    have hb := hg p p.property
    have hsr : s-(p : ℝ) ∈ Icc 0 r :=
      ⟨sub_nonneg.mpr hb.2,(sub_le_self _ hb.1).trans hs.2⟩
    refine low_iter_prefix h hk hb he (ha p) ?_ (hi _ _ hsr (sub_le_sub he le_rfl))
    filter_upwards [hk.1] with ω hω hstop
    exact low_first_lower hω.1 hω.2 hK h₀ hG hf p hstop
  exact (stop_sum hm hd hp).trans (mul_le_mul_of_nonneg_left (ht e s hs he G hg y) hε)

lemma low_iter (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.LowBound u r K) (hK : 0 < K) :
    ∀ n : ℕ, ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ y : ℤ,
      X.law.real (X.lowAt e u (n*(2*K)) y s) ≤ (1/4 : ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro e s _ _ y
    rw [pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    intro e s hs he y
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact low_iter_step h hk ht hK (by positivity) (by positivity) ih e s hs he y

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r H l ξ N A : ℝ}

lemma quarter_floor (t : ℝ) : (1/4:ℝ)^⌊t⌋₊ ≤ Real.exp 6 * Real.exp (-t) := by
  have he : (1/4:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_one_lt_three])
  refine (pow_le_pow_left₀ (by norm_num) he ⌊t⌋₊).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.lt_floor_add_one t]

lemma tail_units (h : LineInput.{v}) (hk : X.KernelInput) (hH : 0 < H)
    (hl : 0 < l) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (hu : X.BoxTail u r l ξ (N*H)) (hd : X.LowBound u r (A*(N*H))) :
    X.Tails (2*A*N)⁻¹ (Real.exp 6) u r l H ξ := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hD : 0 < 2*A*N := by positivity
  intro e he z hz
  let t := (2*A*N)⁻¹*z
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hD.le) (zero_le_one.trans hz)
  have heq : t*(2*A*N) = z := by
    unfold t
    rw [mul_comm _ z,mul_assoc,inv_mul_cancel₀ hD.ne',mul_one]
  have hle : t*N ≤ z := by
    have h' := mul_le_mul_of_nonneg_right (show 1 ≤ 2*A by linarith) (mul_nonneg ht hn.le)
    linarith only [heq,h']
  rw [neg_mul]
  constructor
  · intro i j _ hij
    have hF : ∀ x ∈ Finset.Icc i j, ∀ y ∈ Finset.Icc i j, (x:ℝ)-y ≤ N*H/l := by
      intro x hx y hy
      refine (sub_le_sub (Int.cast_le.mpr (Finset.mem_Icc.mp hx).2)
        (Int.cast_le.mpr (Finset.mem_Icc.mp hy).1)).trans (hij.trans ?_)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hH.le hN) hl.le
    by_cases hr : 0 ≤ r
    · refine (measureReal_mono ?_).trans (hu e r ⟨hr,le_rfl⟩ he t _ hF)
      rintro ω ⟨p,hp,y,hy,x,q,hq,hq'⟩
      refine ⟨p,hp,y,Finset.mem_Icc.mpr hy,x,q,hq,lt_of_le_of_lt ?_ hq'⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hH.le
    have hnil : X.excess u r l H ξ e z i j = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨_,hp,_⟩ => hr (hp.1.trans hp.2)
    rw [hnil,measureReal_empty]
    positivity
  intro p hp
  have h' := low_iter h hk hd (by positivity) ⌊t⌋₊ e p hp (hp.2.trans he) 0
  refine (measureReal_mono ?_).trans (h'.trans (quarter_floor t))
  have hh := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hD.le
  rw [heq] at hh
  intro ω hω
  change z*H < p*X.speed u - X.score (e-p) p u 0 ω at hω
  change X.score (e-p) p u 0 ω - p*X.speed u < -((⌊t⌋₊:ℝ)*(2*(A*(N*H))))
  linarith only [hω,mul_le_mul_of_nonneg_right hh hH.le]

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
