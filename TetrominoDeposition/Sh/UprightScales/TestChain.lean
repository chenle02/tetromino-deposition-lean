/-
Le Chen. I4a, following SQ1 Q4b. Tilt cost by joining intervals, Chapter 20. Adapted for
the anchor field from this project's Ages modules, ChainPiece, ChainLaw, ChainSplit,
ChainTail. Adapted from Sh/Scales/TestChain.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestRestart
public import TetrominoDeposition.Ages.ChainTail
public import TetrominoDeposition.Ages.TailMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (chainCost chain_series chain_reward_bin chain_split_cost shiftBox
  shiftBox_cover shiftBox_diameter chainCost_pos tail_moments tailMomentConstant)

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable (X)

/-- The zero bin is allowed even if every path reward is negative. -/
def chainPiece (a u r l ξ B : ℝ) (F : Finset ℤ) (n : ℕ) : Set Ω :=
  {ω | n = 0 ∨ ∃ y ∈ F, ∃ x q, X.HasScore a r u x y ω q ∧
    (n:ℝ)*B < q - r*X.speed u + l/2 * |(x:ℝ) - y - ξ*r|}

def chainHigh (a w V B z : ℝ) (F : Finset ℤ) : Set Ω :=
  {ω | ∃ y ∈ F, z*B < X.score 0 a w y ω - a*V}

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → AnchorField}
  {a u r l ξ B : ℝ} {F : Finset ℤ}

lemma chainPiece_bound (ht : X.BoxTail u r l ξ B) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) (n : ℕ) :
    X.law.real (X.chainPiece a u r l ξ B F n) ≤ Real.exp 6 * Real.exp (-(n:ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp only [chainPiece, true_or, ofPred_true, probReal_univ, Nat.cast_zero, neg_zero,
      Real.exp_zero, mul_one, Real.one_le_exp_iff]
    norm_num
  refine (measureReal_mono ?_).trans
    (ht (a+r) r ⟨hr, le_rfl⟩ (le_add_of_nonneg_left ha) n F hF)
  intro ω hω
  obtain ⟨y, hy, x, q, hx, hq⟩ := hω.resolve_left hn
  exact ⟨r, ⟨hr, le_rfl⟩, y, hy, x, q, by rwa [add_sub_cancel_right], hq⟩

lemma chainPiece_reads (hs : X.Sees Y a r) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B : ℝ) (F : Finset ℤ) (n : ℕ) : X.Reads Y (X.chainPiece a u r l ξ B F n) := by
  by_cases hn : n = 0
  · simp only [chainPiece, hn, true_or, ofPred_true]
    exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun _ => Iff.rfl⟩
  simp only [chainPiece, hn, false_or]
  refine reads_bex fun y _ => reads_exists fun x => ?_
  exact hs.test hk ha hr u x y
    (fun q => (n:ℝ)*B < q - r*X.speed u + l/2 * |(x:ℝ) - y - ξ*r|)

lemma chainHigh_reads (hs : X.Sees Y 0 a) (hk : X.KernelInput) (ha : 0 ≤ a)
    (w V B z : ℝ) (E : Finset ℤ) : X.Reads Y (X.chainHigh a w V B z E) := by
  unfold chainHigh
  refine reads_bex fun y _ => hs.score hk le_rfl ha w y (fun b => z*B < b - a*V) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

lemma chain_indep (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u l ξ B w V z : ℝ) (F E : Finset ℤ) (n : ℕ) :
    X.law.real (X.chainHigh a w V B z E ∩ X.chainPiece a u r l ξ B F n) =
      X.law.real (X.chainHigh a w V B z E) * X.law.real (X.chainPiece a u r l ξ B F n) := by
  have hp := X.past_sees h le_rfl ha (zero_add a).le
  have hf := X.future_sees h hk ha le_rfl r
  exact (chainHigh_reads hp hk ha w V B z E).indep
    (chainPiece_reads hf hk ha hr u l ξ B F n) (X.clock_cut h a).2.2

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a r u w l ξ B z : ℝ} {F : Finset ℤ}

lemma chain_split (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i : ℝ)-j ≤ B/l)
    (h : ω ∈ X.chainHigh (a+r) w (X.speed u+(w-u)*ξ) B z F) :
    ∃ (n : ℕ) (j : ℤ), ω ∈ X.chainHigh a w (X.speed u+(w-u)*ξ) B
      (z-(n : ℝ)-2+|(j : ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩ X.chainPiece a u r l ξ B F n := by
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨x,q,hq,he⟩ := score_cut (a := 0) hn hd le_rfl ha hr w y
  rw [zero_add] at hq
  rw [← he] at hz
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) (ξ*r) x
  obtain ⟨n,hn',hb⟩ := chain_reward_bin hB
    (q + (u-w)*((x : ℝ)-y) - r*X.speed u + l/2*|(x : ℝ)-y-ξ*r|)
  refine ⟨n,j,⟨x,hx,chain_split_cost hl hB hw hF hy hx hb hz⟩,?_⟩
  exact hn'.imp_right fun hlt => ⟨y,hy,x,_,hq.tilt u,hlt⟩

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r l ξ B w : ℝ}

lemma chain_zero (hk : X.KernelInput) (hB : 0 < B) (z w V : ℝ) (F : Finset ℤ) :
    X.law.real (X.chainHigh 0 w V B z F) ≤ Real.exp (-z/2) := by
  rcases le_or_gt z 0 with hz | hz
  · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith only [hz]))
  have hnil : X.chainHigh 0 w V B z F =ᵐ[X.law] ∅ := by
    filter_upwards [hk.1] with ω hω
    refine iff_of_false ?_ (notMem_empty _)
    rintro ⟨y,_,hy⟩
    rw [score_instant hω.1 hω.2,zero_mul,sub_zero] at hy
    exact hy.not_ge (mul_pos hz hB).le
  rw [measureReal_def,measure_congr hnil,measure_empty,ENNReal.toReal_zero]
  exact (Real.exp_pos _).le

lemma chain_tail (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.BoxTail u r l ξ B)
    (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4) (k : ℕ) :
    ∀ (z : ℝ) (F : Finset ℤ), (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) →
    X.law.real (X.chainHigh (k*r) w (X.speed u+(w-u)*ξ) B z F) ≤
      chainCost^k * Real.exp (-z/2) := by
  induction k with
  | zero =>
    intro z F _
    rw [Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact chain_zero hk hB z _ _ F
  | succ k ih =>
    intro z F hF
    let a := (k:ℝ)*r
    let V := X.speed u + (w-u)*ξ
    let S := fun (n : ℕ) (j : ℤ) =>
      X.chainHigh a w V B (z-n-2+|(j:ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩
        X.chainPiece a u r l ξ B F n
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hr
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    refine chain_series (S := S) (pow_nonneg chainCost_pos.le k) ?_ ?_
    · filter_upwards [hk.1] with ω hω
      exact chain_split hω.1 hω.2 ha hr hl hB hw hF
    intro n j
    unfold S
    rw [chain_indep h hk ha hr]
    exact mul_le_mul (ih _ _ (shiftBox_diameter _ _ _ _))
      (chainPiece_bound ht ha hr hF n) measureReal_nonneg
      (mul_nonneg (pow_nonneg chainCost_pos.le _) (Real.exp_pos _).le)

end

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {r l B D : ℝ}

/-- Integrating the list bound at a height proportional to k gives a uniform
mean cost per interval. The speed limit then applies along the multiples of r. -/
lemma quarter_bound (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.BoxTail 0 r l 0 B) (hr : 0 < r) (hl : 0 < l) (hB : 0 < B) (hD : 0 < D)
    (dec : ∀ k : ℕ, 1 ≤ k → chainCost^k * Real.exp (-(k*D)/2) ≤ 1/2) :
    r * (X.speed (l/4) - X.speed 0) ≤ tailMomentConstant 1 1 * ((D+2)*B) := by
  let w := l/4
  have hw : |w-0| ≤ l/4 := by simp [w,abs_of_pos (by positivity : 0 < l/4)]
  obtain ⟨_,hh⟩ := speed_laws h
  obtain ⟨he,_,_,lim,_⟩ := hh Ω X.law X.N X.clocks
  rw [← he] at lim
  have hm : Tendsto (fun k : ℕ => X.mean (k*r) w / (k*r)) atTop (𝓝 (X.speed w)) := by
    have hi : Tendsto (fun k : ℕ => (k:ℝ)*r) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hr
    refine ((lim w).comp (tendsto_real_toNNReal_atTop.comp hi)).congr' ?_
    filter_upwards with k
    simp only [Function.comp_apply,Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hr.le),
      mean,X.score_zero,physical,Upright.Growth.mean]
  apply (le_div_iff₀' hr).mp
  refine le_of_tendsto (hm.sub_const (X.speed 0)) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk'
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  have hk₀ := zero_lt_one.trans_le h₁
  let m := (k:ℝ)*r*X.speed 0
  let Y := fun ω => max (X.score 0 (k*r) w 0 ω - m) 0
  have hI := X.score_integrable h 0 (k*r) w 0
  have hY : Integrable Y X.law := (hI.sub (integrable_const m)).pos_part
  have hn : ∀ᵐ ω ∂X.law, 0 ≤ Y ω := Eventually.of_forall fun _ => le_max_right _ _
  have hc : 0 < (k:ℝ)*((D+2)*B) := by positivity
  have hbound (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z*(k*((D+2)*B)) < Y ω} ≤ 1 * Real.exp (-(1:ℝ)*z) := by
    have hf : ∀ i ∈ ({0} : Finset ℤ), ∀ j ∈ ({0} : Finset ℤ), (i:ℝ)-j ≤ B/l := by
      simpa using (div_pos hB hl).le
    have ht' := chain_tail h hk ht hr.le hl hB hw k (k*D+2*z) {0} hf
    simp only [mul_zero,add_zero] at ht'
    refine (measureReal_mono ?_).trans (ht'.trans ?_)
    · intro ω hω
      refine ⟨0,Finset.mem_singleton_self _,?_⟩
      have hle : (k*D+2*z)*B ≤ z*(k*((D+2)*B)) := by
        have ha := mul_le_mul_of_nonneg_right hz (mul_pos hk₀ hD).le
        have hb := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hz)
        rw [← mul_assoc z,← mul_assoc (z*(k:ℝ))]
        apply mul_le_mul_of_nonneg_right _ hB.le
        linarith only [ha,hb]
      exact lt_of_le_of_lt hle ((lt_max_iff.mp (show z*(k*((D+2)*B)) < Y ω from hω)).resolve_right
        (not_lt.mpr (mul_nonneg (zero_le_one.trans hz) hc.le)))
    · rw [show -(k*D+2*z)/2 = -(k*D)/2 + -(1:ℝ)*z by ring,Real.exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((dec k hk').trans (by norm_num)) (Real.exp_pos _).le
  have hi := (tail_moments hY.aestronglyMeasurable.aemeasurable hn one_pos hc hbound).2.2.1
  have hmean : X.mean (k*r) w - m ≤ ∫ ω, Y ω ∂X.law := by
    have hlt := integral_mono (hI.sub (integrable_const m)) hY (fun _ => le_max_left _ _)
    rwa [integral_sub' hI (integrable_const m),integral_const,probReal_univ,one_smul] at hlt
  change X.mean (k*r) w / (k*r) - X.speed 0 ≤ _
  rw [show X.mean (k*r) w / (k*r) - X.speed 0 = (X.mean (k*r) w - m)/(k*r) by
    unfold m; rw [sub_div,mul_div_cancel_left₀ _ (mul_pos hk₀ hr).ne']]
  exact (div_le_div_of_nonneg_right (hmean.trans hi) (mul_pos hk₀ hr).le).trans_eq
    (by rw [mul_left_comm,mul_div_mul_left _ _ hk₀.ne'])

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
