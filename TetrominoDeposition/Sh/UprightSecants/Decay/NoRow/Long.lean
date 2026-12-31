/-
Le Chen. I4b, following SQ1 Q5d(c). Long optimal paths force a rich box and bound low
gains. Adapted from this project’s Ages modules, GapLongWinner, GapLong, GapRichLaw, GapRich,
GapLower. Adapted from Sh/Decay/NoRow/Long.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Pieces
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Tests
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Flat
public import TetrominoDeposition.Ages.FractionDecay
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

open Confined
open Ages.Diagram (fraction_increase)

namespace GapSetup

private lemma quarter {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ z : ℝ, 1 ≤ z ∧ D * Real.exp (-d*z) ≤ 1/4 := by
  let z := max 1 (4*D/d)
  have hz : 4*D ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hz,Real.add_one_le_exp (d*z)]

private lemma stretch {b B r z C L : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (h : B/b ≤ L*r) (hc : z*L ≤ C) : z*B ≤ C*r*b := by
  calc
    z*B ≤ z*(L*r*b) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp h) hz
    _ = z*L*r*b := by ring
    _ ≤ C*r*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr) hb.le

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma long_winner (G : X.GapSetup ν cap) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ n : ℕ, 1 ≤ n →
      X.law.real ({ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.height t ≤
        X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) (C*n*X.width t))ᶜ)ᶜ ≤ 1/2 := by
  obtain ⟨z,hz,pz⟩ := quarter G.hk G.K
  obtain ⟨w,hw,pw⟩ := quarter G.hd G.D
  let C := max 1 (max (z*G.scale*G.L) (G.D*w*G.L))
  have hC : z*G.scale*G.L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : G.D*w*G.L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro t ht n hn
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have hT : t ≤ n*t := le_mul_of_one_le_left h0.le (by exact_mod_cast hn)
  obtain ⟨_,hB,hW⟩ := G.ratios t ht (n*t) hT
  rw [mul_div_cancel_right₀ _ h0.ne'] at hB hW
  let D := X.height (n*t)
  have hD : D ≤ G.scale * X.height (n*t) :=
    le_mul_of_one_le_left (G.B_pos (ht.trans hT)).le (le_max_left _ _)
  have tail := G.tails (ht.trans hT)
  have hb : z*D ≤ C*(n:ℝ)^(1-G.ζ)*X.height t := by
    refine (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hz)).trans ?_
    rw [← mul_assoc]
    exact stretch (G.B_pos ht) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (zero_le_one.trans hz) G.hscale.le) hB hC
  have hr := stretch (G.W_pos ht) (Nat.cast_nonneg n)
    (mul_nonneg G.hD.le (zero_le_one.trans hw)) hW hC'
  have hs := (winner_shortfall G.line tail (h0.le.trans hT) hz 0).trans pz
  have hp := (G.stat.1 (n*t) (ht.trans hT) w hw).trans pw
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  intro ω hω
  by_cases he : ω ∈ X.leaves (n*t) (C*n*X.width t)
  · obtain ⟨cs,i,hm,j,hj,hi⟩ := he
    exact .inr ⟨cs,i,hm,j,hj,hr.trans_lt hi⟩
  · exact .inl (hb.trans_lt (lt_sub_comm.mp (lt_of_not_ge fun h => hω ⟨h,he⟩)))

end GapSetup

namespace GapSetup

private lemma above_average {n : ℕ} {q : ℕ → ℝ} {b : ℝ} (hn : 1 ≤ n)
    (hs : n*b ≤ ∑ j ∈ Finset.range n, q j) :
    ∃ j ∈ Finset.range n, b ≤ q j := by
  by_contra! h
  have he := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  have hlt := Finset.sum_lt_sum_of_nonempty he (g := fun _ => b) h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlt
  exact hlt.not_ge hs

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private lemma lower_reward {a t W q b : ℝ} {pos : Bool} (h : b ≤ q) :
    X.boxReward a t W q pos ⊆ X.boxReward a t W b pos := by
  rintro ω ⟨x,y,hx,hy,hs,cs,k,hr,hc,hq⟩
  exact ⟨x,y,hx,hy,hs,cs,k,hr,hc,h.trans hq⟩

lemma long_pieces (G : X.GapSetup ν cap) {C t : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t)
    (n : ℕ) (hn : 1 ≤ n)
    (hp : X.law.real ({ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.height t ≤
      X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) (C*n*X.width t))ᶜ)ᶜ ≤ 1/2) :
    (1:ℝ)/2 ≤ ∑ j ∈ Finset.range n, X.law.real
      (X.boxReward (((n-1-j:ℕ):ℝ)*t) t (C*n*X.width t)
        (t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.height t) true ∪
       X.boxReward (((n-1-j:ℕ):ℝ)*t) t (C*n*X.width t)
        (t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.height t) false) := by
  let W := C*n*X.width t
  let b := t*X.speed 0 - C*(n:ℝ)^(-G.ζ)*X.height t
  let E := fun j : ℕ => X.boxReward (((n-1-j:ℕ):ℝ)*t) t W b true ∪
    X.boxReward (((n-1-j:ℕ):ℝ)*t) t W b false
  let A := {ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-G.ζ)*X.height t ≤
    X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) W)ᶜ
  change X.law.real Aᶜ ≤ 1/2 at hp
  have hu : X.law.real univ ≤ X.law.real (Aᶜ ∪ ⋃ j ∈ Finset.range n, E j) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.kernel.1] with ω hω _
    by_cases h : ω ∈ A
    · have hW : 0 ≤ W := mul_nonneg (mul_nonneg (zero_le_one.trans hC)
        (Nat.cast_nonneg _)) (G.W_pos ht).le
      obtain ⟨_,q,_,_,hq,hp'⟩ := gap_pieces hω.1 hω.2 (zero_le_one.trans ht) n hW h.2
      have hs : n*b ≤ ∑ j ∈ Finset.range n, q j := by
        rw [hq]
        refine le_trans (le_of_eq ?_) h.1
        dsimp only [b]
        rw [sub_eq_add_neg 1 G.ζ,Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_one]
        ring
      obtain ⟨j,hj,hb⟩ := above_average hn hs
      exact .inr (mem_iUnion₂.mpr ⟨j,hj,union_subset_union (lower_reward hb)
        (lower_reward hb) (hp' j (Finset.mem_range.mp hj)).2⟩)
    · exact .inl h
  have h := hu.trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  refine le_trans ?_ (measureReal_biUnion_finset_le (Finset.range n) E)
  linarith only [hp,h]

end GapSetup

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

lemma boxReward_union_law (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ t) (W b : ℝ) :
    X.law.real (X.boxReward a t W b true ∪ X.boxReward a t W b false) =
      X.law.real (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false) := by
  have he (s : ℝ) := (box_test X s t W b true).union (box_test X s t W b false)
  have hd := (hk.shifted_law a ha t ht 0).trans (hk.shifted_law 0 le_rfl t ht 0).symm
  unfold Measure.real
  rw [measure_congr (he a),measure_congr (he 0)]
  exact congrArg ENNReal.toReal
    (hd.measure_mem_eq ((test_meas X t W b true).union (test_meas X t W b false)))

namespace GapSetup

variable {ν : Measure (Profile ℝ)} {cap ε : ℝ}

lemma rich_piece (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A p : ℝ, 1 ≤ A ∧ 0 < p ∧ ∀ t : ℝ, 1 ≤ t →
      let W := A*X.width t
      let b := t*X.speed 0-ε*X.height t
      p ≤ X.law.real (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false) := by
  obtain ⟨C,hC,hwin⟩ := G.long_winner
  obtain ⟨n,hn,hq⟩ := ((eventually_ge_atTop 1).and (fraction_increase G.hζ (C/ε))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hc : C*(n:ℝ)^(-G.ζ) ≤ ε := by
    rw [Real.rpow_neg hn₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' he).mp hq
  refine ⟨C*n,(1/2)/(n:ℝ),one_le_mul_of_one_le_of_one_le hC hn',by positivity,?_⟩
  intro t ht W b
  let q := t*X.speed 0-C*(n:ℝ)^(-G.ζ)*X.height t
  have hb : b ≤ q := sub_le_sub_left (mul_le_mul_of_nonneg_right hc (G.B_pos ht).le) _
  have hu (pos : Bool) : X.boxReward 0 t W q pos ⊆ X.boxReward 0 t W b pos := by
    rintro ω ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hk⟩
    exact ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hb.trans hk⟩
  have hs := G.long_pieces hC ht n hn (hwin ht n hn)
  have ht₀ := zero_le_one.trans ht
  have he' (j : ℕ) := boxReward_union_law G.kernel
    (mul_nonneg (Nat.cast_nonneg (n-1-j)) ht₀) ht₀ W q
  change (1:ℝ)/2 ≤ ∑ j ∈ Finset.range n, X.law.real
    (X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q true ∪ X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q false) at hs
  simp only [he',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact ((div_le_iff₀' hn₀).mpr hs).trans (measureReal_mono (union_subset_union (hu _) (hu _)))

end GapSetup

end

section

namespace GapSetup

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε : ℝ}

lemma rich_at (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → ∀ a : ℝ, 0 ≤ a → ∀ pos : Bool,
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*X.width t ∧
        |(y:ℝ)| ≤ A*X.width t ∧ (if pos then y ≤ x else x ≤ y) ∧
        ∃ q, X.HasScore a t 0 x y ω q ∧ t*X.speed 0-ε*X.height t ≤ q}ᶜ ≤ ε := by
  obtain ⟨A,p,hA,hp,hpiece⟩ := G.rich_piece he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show 1-p/2 < 1 by linarith)
  have hn' : 1 ≤ 5*(n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨(5*(n:ℝ)+1)*A,one_le_mul_of_one_le_of_one_le hn' hA,?_⟩
  intro t ht a ha pos
  have hW := one_le_mul_of_one_le_of_one_le hA (G.W_one ht)
  have h := gap_confined_at G.line G.kernel ha (zero_le_one.trans ht) hW (hpiece t ht) n pos
  simpa only [mul_assoc] using h.trans hn.le

lemma rich (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → ∀ pos : Bool,
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*X.width t ∧
        |(y:ℝ)| ≤ A*X.width t ∧ (if pos then y ≤ x else x ≤ y) ∧
        ∃ q, X.HasScore 0 t 0 x y ω q ∧ t*X.speed 0-ε*X.height t ≤ q}ᶜ ≤ ε := by
  obtain ⟨A,hA,h⟩ := G.rich_at he
  exact ⟨A,hA,fun t ht => h t ht 0 le_rfl⟩

end GapSetup

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma gain_lower (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (ν.prod X.law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ := by
  have hν := G.limit.1
  let η := min (min (ε/4) (δ/8)) (1/4)
  have hη : 0 < η := by unfold η; positivity
  have hη₀ : η ≤ 1/4 := min_le_right _ _
  have hη₁ : η ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ δ/8 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨A,hA,hr⟩ := G.rich hη
  have ha := zero_lt_one.trans_le hA
  filter_upwards [Y.point_small hA hη hη G,Y.test_prob G hA hη (div_pos hη ha)
    hη (div_le_self hη.le hA)] with n hp ht
  have hu : X.law.real (Y.richEvent n A η true ∩ Y.richEvent n A η false)ᶜ ≤ 2*η := by
    rw [compl_inter,two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (hr _ (Y.one n) true) (hr _ (Y.one n) false))
  have hv : (ν.prod X.law).real (Y.lowTest n A η) ≤ 2*η + 2*η := by
    refine fiber_upper (by linarith only [hη₀]) (by positivity) hu
      (Y.lowTest_measurable _ _ _).nullMeasurableSet ?_
    filter_upwards [G.kernel.1] with ω hω
    exact Y.low_fiber G hω.1 hω.2 hA hp
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hv ht).trans (by linarith only [hη₂,hη])))
  intro z hz
  by_cases hb : z ∈ Y.testBad n A η (η/A)
  · exact Or.inr hb
  exact Or.inl ⟨lt_of_lt_of_le hz (neg_le_neg (mul_le_mul_of_nonneg_right
    (show 4*η ≤ ε by linarith only [hη₁]) (G.B_pos (Y.one n)).le)),hb⟩

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
