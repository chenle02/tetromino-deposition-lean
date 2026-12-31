/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Exchange two directed paths to obtain a
common near-optimal start. Book, Chapter 20. Adapted from Sh/Scales/PairCommon.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairIterate
public import TetrominoDeposition.Sh.UprightScales.PairScales
public import TetrominoDeposition.Sh.UprightScales.PairBonds

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

variable {n j : ℕ} {M R A d : ℝ}

def common (m : Counts) (T : Time) (n : ℕ) (R : ℝ) : Prop :=
  ∃ x : ℤ, (∃ p : ℝ, best (3/4) m full 0 T x 0 = ↑p ∧ run (3/4) m full 0 0 T 0 - p ≤ R) ∧
    (∃ p : ℝ, best (3/4) m full 0 T x n = ↑p ∧ run (3/4) m full 0 0 T n - p ≤ R)

lemma reverse_pair {m : Counts} (hm : good m) (hN : (n:ℝ) ≤ a)
    (h₁ : anchorField (3/4) m ∈ reach T 1 a b)
    (h₂ : shift (n:ℤ) (anchorField (3/4) m) ∈ reach T (-1) a b)
    (h₃ : flat T 0 (anchorField (3/4) m) ≤ z)
    (h₄ : flat T n (anchorField (3/4) m) ≤ z) (hR : 2*(z-b) ≤ R) :
    common m T n R := by
  obtain ⟨x,hx,h⟩ := h₁
  obtain ⟨i,hi,h'⟩ := h₂
  let y : ℤ := n+i
  have hy : anchorField (3/4) m ∈ hit T y n b := by
    simpa [hit,shift,y] using h'
  have hor : y ≤ x := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have he : (n:ℝ)+i ≤ x := by linarith only [hN,hx,hi,hn]
    exact_mod_cast he
  have h₅ := (hit_zero hm _ _ _ _).mp h
  have h₆ := (hit_zero hm _ _ _ _).mp hy
  have ht : (0:Time) ≤ T := bot_le
  obtain ⟨p,hp,_⟩ := optimal hm ht (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₅))
  obtain ⟨q,hq,_⟩ := optimal hm ht (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₆))
  rw [hp,WithBot.coe_le_coe] at h₅
  rw [hq,WithBot.coe_le_coe] at h₆
  obtain ⟨u,v,hu,hv,he⟩ := exchange_best hm ht (Int.natCast_nonneg n) hor hp hq
  have hh := (run_best (3/4) full hm ht 0 0).1 y u hu
  have hh' := (run_best (3/4) full hm ht 0 0).1 x p hp
  rw [Pi.zero_apply,zero_add] at hh hh'
  rw [flat_run hm] at h₃ h₄
  refine ⟨x,⟨p,hp,?_⟩,⟨v,hv,?_⟩⟩ <;> linarith

lemma flat_high (I : AnchorLayer.{u}) (H : Clocks P N) (ht : Tails.{u} v T B h C c)
    (hB : 0 < B) (hh : 0 < h) (hz : 1 ≤ z) (i : ℤ) :
    P.real {ω | z*B < flat T i (field N ω) - T*v} ≤ C * Real.exp (-(c*z)) := by
  have hm : MeasurableSet {X | z*B < flat T 0 X - T*v} :=
    measurableSet_lt measurable_const ((flat_m _ _).sub measurable_const)
  have he := eq_law ((fields I H).2.1 i) hm
  simp only [preimage_ofPred_eq,flat,shift,zero_add] at he
  exact le_trans (le_of_eq he) (upper I H ht hB hh hz)

lemma two_paths (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hB : 0 < B) (hh : 0 < h) (hj : 1 ≤ (j:ℝ))
    (hn : (n:ℝ) ≤ a) (hR : 2*(j*B + T*v - b) ≤ R)
    (hp : ∀ σ ∈ ({1,-1} : Set ℝ),
      P.real (field N ⁻¹' (reach T σ a b)ᶜ) ≤ 2 * Real.exp (-(d*j))) :
    P.real {ω | ¬ common (N ω) T n R} ≤
      4*Real.exp (-(d*j)) + 2*C*Real.exp (-(c*j)) := by
  have hl := hp (-1) (by simp)
  rw [← eq_law ((fields I H).2.1 n) (reach_m _ _ _ _).compl] at hl
  have hu := add_le_add (add_le_add (hp 1 (by simp)) hl)
    (add_le_add (flat_high I H ht hB hh hj 0) (flat_high I H ht hB hh hj n))
  refine le_trans (mono_ae ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans
      (hu.trans_eq (by ring))))
  filter_upwards [(fields I H).1] with ω hm hω
  by_contra hf
  apply hω
  refine reverse_pair hm hn ?_ ?_ ?_ ?_ hR
  · exact not_not.mp fun ha => hf (.inl (.inl ha))
  · exact not_not.mp fun ha => hf (.inl (.inr ha))
  · exact sub_le_iff_le_add.mp (le_of_not_gt fun ha => hf (.inr (.inl ha)))
  · exact sub_le_iff_le_add.mp (le_of_not_gt fun ha => hf (.inr (.inr ha)))

def CommonTail (P : Measure Ω) (N : Ω → Counts) (T : Time) (n : ℕ) (R C d : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ order T →
    P.real {ω | ¬ common (N ω) T n (j*R)} ≤ C*Real.exp (-(d*j))

lemma common_tail {k : ℝ} (hk : 0 < k) (hM : 1 ≤ M) (C : ℝ)
    (hc : 0 < c) {K : ℝ} (hK : 0 < K) :
    ∃ G d : ℝ, 0 < G ∧ 0 < d ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), AnchorLayer.{u} → Clocks P N →
      ∀ (T : Time) (v B h : ℝ), 0 < B → 0 < h → Tails.{u} v T B h K c →
      Pieces.{u} v k C M B (B/h) T →
      CommonTail P N T ⌊k/4*(B/h)⌋₊ (G*B) (4+2*K) d := by
  obtain ⟨A,d,hA,hd,he⟩ := directed.{u} hk C
  have hm := zero_lt_one.trans_le hM
  refine ⟨2*(1+A*M),min d c,by positivity,lt_min hd hc,?_⟩
  intro Ω _ P _ N I H T v B h hB hh ht pieces' j hj hjq
  obtain ⟨r,D,W,hjr,hD,hW,hDM,hw,hr,hl⟩ := pieces' j hj hjq
  have hn := (Nat.floor_le (by positivity : 0 ≤ k/4*(B/h))).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hp (σ : ℝ) (hσ : σ ∈ ({1,-1} : Set ℝ)) :
      P.real (field N ⁻¹' (reach T σ (k/4*(j*W)) (T*v - j*A*D))ᶜ) ≤
        2 * Real.exp (-(d*j)) := by
    have ha : |σ| = 1 ∧ Choice.{u} v r D W C k σ := by
      rcases hσ with rfl|hσ
      · exact ⟨abs_one,hr⟩
      rw [mem_singleton_iff] at hσ
      subst σ
      exact ⟨by simp,hl⟩
    simpa only [hjr] using he Ω P N I H r v D W σ hW hD ha.1 ha.2 j
  refine (two_paths I H ht hB hh hj' hn ?_ hp).trans ?_
  · linarith only [mul_le_mul_of_nonneg_left hDM (show 0 ≤ (j:ℝ)*A by positivity)]
  · rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
        (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))))
        (by positivity))

end TetrominoDeposition.Sh.UprightScales.Compare
