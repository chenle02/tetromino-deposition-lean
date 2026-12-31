/-
Le Chen. I4b, following SQ1 Q5d(c). Counting sequences of intervals with low variation.
Adapted from this project’s Ages modules, GapBoxExpCut, GapBoxExp, GapCount, GapTooFew.
Adapted from Sh/Decay/NoRow/Count.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Interval
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Long
public import TetrominoDeposition.Ages.GapBoxExpScale
public import TetrominoDeposition.Ages.GapBoxExpSum
public import TetrominoDeposition.Ages.GapCountLists
public import TetrominoDeposition.Ages.GapTooFewSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (box_exp_moment box_exp_mean box_exp_test box_exp_sum
  gap_count_lists fraction_increase)
open Ages.Diagram.GapRow (too_few_sum)

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ} (G : X.GapSetup ν cap)

include G in
lemma box_cut (ht : 0 ≤ t) (n : ℕ) (F : ℕ → Finset ℤ) (hF : ∀ j, (F j).Nonempty)
    {g : ℝ → ℝ} (hg : Measurable g) {m : ℕ} (hm : m < n) :
    let f := fun j ω => g (X.boxMax (((n-1-j:ℕ):ℝ)*t) t (F j) (hF j) ω)
    IndepFun (fun ω => Real.exp (∑ j ∈ Finset.range m, f j ω))
      (fun ω => Real.exp (f m ω)) X.law := by
  intro f
  let a := fun j : ℕ => ((n-1-j:ℕ):ℝ)*t
  have ha (j : ℕ) : 0 ≤ a j := by unfold a; positivity
  have hcut := add_nonneg (ha m) ht
  have hsum (r : ℕ) (hr : r ≤ m) :
      ∃ w : AnchorField → ℝ, Measurable w ∧
        (fun ω => ∑ j ∈ Finset.range r, f j ω) =ᵐ[X.law] w ∘ X.future (a m+t) := by
    induction r with
    | zero => exact ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ => by simp⟩
    | succ j ih =>
      obtain ⟨w,hw,he⟩ := ih (Nat.le_of_succ_le hr)
      have hle : a m + t ≤ a j := by
        unfold a
        rw [← add_one_mul,← Nat.cast_succ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ht
      have hs := X.future_sees G.line G.kernel hcut hle t
      obtain ⟨w',hw',he'⟩ := G.box_reader hs (ha j) ht (F j) (hF j)
      refine ⟨fun y => w y + g (w' y),hw.add (hg.comp hw'),?_⟩
      filter_upwards [he,he'] with ω hw₁ hw₂
      rw [Finset.sum_range_succ,hw₁]
      exact congrArg (fun x => w (X.future (a m+t) ω) + g x) hw₂
  obtain ⟨w,hw,he⟩ := hsum m le_rfl
  have hs := X.past_sees G.line (ha m) ht (le_refl (a m+t))
  obtain ⟨w',hw',he'⟩ := G.box_reader hs (ha m) ht (F m) (hF m)
  have hi := (X.clock_cut G.line (a m+t)).2.2.symm.comp hw.exp (hg.comp hw').exp
  refine hi.congr ?_ ?_
  · filter_upwards [he] with ω hω using congrArg Real.exp hω.symm
  · filter_upwards [he'] with ω hω using congrArg (Real.exp ∘ g) hω.symm

end GapSetup

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma box_exp (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ (n : ℕ) (F : ℕ → Finset ℤ) (hF : ∀ j : ℕ, (F j).Nonempty),
      (∀ j < n, ∀ i ∈ F j, ∀ l ∈ F j, (i:ℝ)-l ≤ X.width t) →
      (∀ j < n, (∫ ω, (F j).sup' (hF j) (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0-c*X.height t) →
      X.law.real {ω | (n:ℝ)*(t*X.speed 0 - c/2*X.height t) ≤
        ∑ j ∈ Finset.range n, (F j).sup' (hF j)
          (fun i => X.score (((n-1-j:ℕ):ℝ)*t) t 0 i ω)} ≤ Real.exp (-d*n) := by
  obtain ⟨r,d,hr,hd,hstep⟩ := box_exp_moment.{v} G.hk (div_pos hc G.hscale) (2*G.K)
  refine ⟨d,hd,?_⟩
  intro t ht n F hF hw hm
  let B := X.height t
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let g (x : ℝ) := r*((x-t*X.speed 0)/(G.scale*B)+(c/G.scale)/2)
  have hg : Measurable g := measurable_const.mul
    (((measurable_id.sub measurable_const).div_const _).add measurable_const)
  let f := fun j ω => g (X.boxMax (a j) t (F j) (hF j) ω)
  have hi (j : ℕ) (hj : j < n) : Integrable (fun ω => Real.exp (f j ω)) X.law ∧
      (∫ ω, Real.exp (f j ω) ∂X.law) ≤ Real.exp (-d) := by
    have hI := G.box_max_integrable 0 t (F j) (hF j)
    have hM := box_exp_mean (a := t*X.speed 0) (c := c) hI (G.B_pos ht) G.hscale (hm j hj)
    obtain ⟨h₁,h₂⟩ := hstep ((hI.sub (integrable_const _)).div_const _) hM
      (G.box_max_tail ht (F j) (hF j) (hw j hj))
    have he := (G.box_max_law (a j) t (F j) (hF j)).comp hg.exp
    exact ⟨he.integrable_iff.mpr h₁,he.integral_eq.trans_le h₂⟩
  refine (measureReal_mono ?_).trans
    (box_exp_sum hi (fun _ hj => G.box_cut (zero_le_one.trans ht) n F hF hg hj))
  intro ω hω
  exact box_exp_test (a := t*X.speed 0) (c := c) (G.B_pos ht) G.hscale hr
    (fun j => X.boxMax (a j) t (F j) (hF j) ω) hω

end GapSetup

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma low_variation (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ᶠ t : ℝ in atTop,
      X.mean t 0 ≤ t*X.speed 0-c*X.height t →
      X.law.real {ω | ∃ x : ℕ → ℤ, ∃ q : ℕ → ℝ, x 0 = 0 ∧
        (∑ j ∈ Finset.range n, |(x (j+1):ℝ)-x j|) ≤ δ*n*X.width t ∧
        (n:ℝ)*(t*X.speed 0-c/4*X.height t) ≤ ∑ j ∈ Finset.range n, q j ∧
        ∀ j < n, X.HasScore (((n-1-j:ℕ):ℝ)*t) t 0 (x (j+1)) (x j) ω (q j)} ≤ 1/4 := by
  obtain ⟨ρ,hρ,hmean⟩ := G.box_mean hc
  obtain ⟨d,hd,hbox⟩ := G.box_exp (half_pos hc)
  obtain ⟨δ,hδ,N,hlist⟩ := gap_count_lists hd
  refine ⟨δ*ρ,mul_pos hδ hρ.1,N,?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop (1:ℝ),hmean] with t ht hm
  intro hloss
  obtain ⟨L,F,hL,hF,hw,hcover⟩ := hlist n hn _ (mul_pos hρ.1 (G.W_pos ht))
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let E (y : ℕ → ℤ) := {ω | (n:ℝ)*(t*X.speed 0-c/4*X.height t) ≤
    ∑ j ∈ Finset.range n, (F y j).sup' (hF y j) (fun i => X.score (a j) t 0 i ω)}
  have he (y : ℕ → ℤ) (_ : y ∈ L) : X.law.real (E y) ≤ Real.exp (-d*n) := by
    have hr := mul_le_of_le_one_left (G.W_pos ht).le hρ.2
    have hp := hbox ht n (F y) (hF y)
      (fun j _ i hi l hl => (hw y j i hi l hl).trans hr)
      (fun j _ => hm hloss (F y j) (hF y j) (hw y j))
    rw [show c/2/2 = c/4 by ring] at hp
    exact hp
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := X.law) L E).trans
    ((Finset.sum_le_sum he).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.kernel.1] with ω hω h
    obtain ⟨x,q,hx,hv,hs,hq⟩ := h
    obtain ⟨y,hy,hy'⟩ := hcover x hx (hv.trans_eq (by ring))
    refine mem_iUnion₂.mpr ⟨y,hy,hs.trans (Finset.sum_le_sum ?_)⟩
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ((hq j hj').le_score hω.1 hω.2).trans
      (Finset.le_sup' (fun i => X.score (a j) t 0 i ω) (hy' j hj'))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact hL

end GapSetup

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma too_few (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {β c : ℝ} (hb : 0 < β)
    (hc : 0 < c) (hp : Y.Penalty β)
    (hm : ∀ᶠ n in atTop, X.mean (Y.time n) 0 ≤ Y.time n*X.speed 0 - c*Y.B n) : False := by
  obtain ⟨δ,hd,N,hcount⟩ := G.low_variation hc
  obtain ⟨C,hC,hwinner⟩ := G.long_winner
  let ε := min (c/4) (β*δ/2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk,hN,hK⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop N).and (fraction_increase G.hζ (C/ε)))).exists
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hA := one_le_mul_of_one_le_of_one_le hC (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  have hbad := hp _ hA ε he ((1/8)/(k:ℝ)) (by positivity)
  obtain ⟨n,hp',hm',hc'⟩ := (hbad.and (hm.and (Y.grow.eventually (hcount k hN)))).exists
  let t := Y.time n
  let a (j : ℕ) := ((k-1-j:ℕ):ℝ)*t
  let W := C*k*Y.W n
  let E (j : ℕ) := {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
    ∃ q, X.HasScore (a j) t 0 x y ω q ∧
      t*X.speed 0 + ε*Y.B n - β*Y.H n*|(x:ℝ)-y| < q}
  have ht : 0 ≤ t := zero_le_one.trans (Y.one n)
  have hE : X.law.real (⋃ j ∈ Finset.range k, E j) ≤ 1/8 := by
    refine (measureReal_biUnion_finset_le _ E).trans ((Finset.sum_le_sum
      (fun j _ => hp' (a j) (mul_nonneg (Nat.cast_nonneg _) ht))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hk₀.ne']
  let A := {ω | (k:ℝ)*t*X.speed 0-C*(k:ℝ)^(1-G.ζ)*Y.B n ≤ X.score 0 (k*t) 0 0 ω} ∩
    (X.leaves (k*t) W)ᶜ
  have ha : X.law.real Aᶜ ≤ 1/2 := hwinner (Y.one n) k hk
  have hu := (measureReal_union_le _ _).trans (add_le_add ha hE)
  have hall : X.law.real univ ≤ 1/2+1/8+1/4 := by
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu (hc' hm')))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.kernel.1] with ω hω _
    by_cases hw : ω ∈ A
    · by_cases h : ω ∈ ⋃ j ∈ Finset.range k, E j
      · exact .inl (.inr h)
      have hW : 0 ≤ W := mul_nonneg (zero_le_one.trans hA) (G.W_pos (Y.one n)).le
      obtain ⟨x,q,hx,hx',hs,hr⟩ := gap_pieces hω.1 hω.2 ht k hW hw.2
      have hq (j : ℕ) (hj : j < k) :
          q j ≤ t*X.speed 0 + ε*Y.B n - β*Y.H n*|(x (j+1):ℝ)-x j| := by
        refine le_of_not_gt fun h' => h (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩)
        exact ⟨_,_,hx' _ hj,hx' _ hj.le,_,(hr j hj).1,h'⟩
      obtain ⟨hv,hs'⟩ := too_few_sum he (min_le_left _ _) (min_le_right _ _) hb
        (G.H_pos (Y.one n)) (G.B_pos (Y.one n)) (Y.WH G n) hk hK
        ((show (k:ℝ)*t*X.speed 0-C*(k:ℝ)^(1-G.ζ)*Y.B n ≤ _ from hw.1).trans_eq hs.symm) hq
      exact .inr ⟨x,q,hx,hv,hs',fun j hj => (hr j hj).1⟩
    · exact .inl (.inl hw)
  norm_num [probReal_univ] at hall

end GapRow

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
