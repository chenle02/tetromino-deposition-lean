/-
Le Chen. I4b, following SQ1 Q5d(c). Winning sites and the vanishing slope. The exchange
argument is from Sh/UprightScales/ChoiceExchange. Adapted from this project’s Ages modules,
GapStationaryWinnerCross, GapStationaryWinnerTail, GapStationaryWinnerPoint,
GapStationaryWinner, GapNonzeroCost, GapNonzero. Adapted from Sh/Decay/NoRow/Winning.lean for
the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Penalty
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

section
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u r p q : ℝ} {x y i j : ℤ}

lemma exchange_scores (_h : LineInput.{v}) (hn : good (X.N ω)) (hxy : x < y)
    (hji : j ≤ i) (hp : X.HasScore 0 r u i x ω p) (hq : X.HasScore 0 r u j y ω q) :
    ∃ a b, X.HasScore 0 r u j x ω a ∧ X.HasScore 0 r u i y ω b ∧ p+q ≤ a+b := by
  obtain ⟨k,hk,rfl⟩ := hp
  obtain ⟨m,hm,rfl⟩ := hq
  obtain ⟨a,b,ha,hb,hab⟩ := UprightScales.exchange_best hn (X.slab 0 r).property hxy.le hji hk hm
  refine ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  linarith only [hab]

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

/-- The signed endpoint y probes starts beyond twice its distance from zero. -/
def beyond (X : Diagram Ω) (t : ℝ) (y : ℤ) : Set (Profile ℝ × Ω) :=
  {z | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 t 0 x 0 z.2 q ∧
    X.evolve t z.1 z.2 0 = z.1 x + q ∧ 2*|(y:ℝ)| < |(x:ℝ)| ∧
    ((0 < y ∧ 0 < x) ∨ (y < 0 ∧ x < 0))}

lemma beyond_exchange {P : Profile ℝ} {ω : Ω} {y i : ℤ} {t : ℝ}
    (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hb : (P,ω) ∈ beyond X t y) (hi : |(i:ℝ)| ≤ 2*|(y:ℝ)|)
    (hw : X.HasScore 0 t 0 i y ω (X.score 0 t 0 y ω)) :
    ∃ p, X.HasScore 0 t 0 i 0 ω p ∧
      X.score 0 t 0 y ω - p ≤ repin (X.evolve t P ω) y := by
  obtain ⟨x,q,hq,he,hx,hs⟩ := hb
  change X.evolve t P ω 0 = P x + q at he
  have hx' := hi.trans_lt hx
  obtain ⟨p,r,hp,hr,hle⟩ : ∃ p r, X.HasScore 0 t 0 i 0 ω p ∧
      X.HasScore 0 t 0 x y ω r ∧ q + X.score 0 t 0 y ω ≤ p+r := by
    rcases hs with ⟨hy,hx₀⟩ | ⟨hy,hx₀⟩
    · rw [abs_of_pos (Int.cast_pos.mpr hx₀)] at hx'
      have hix : (i:ℝ) ≤ x := (le_abs_self _).trans hx'.le
      exact exchange_scores h hn hy (Int.cast_le.mp hix) hq hw
    · rw [abs_of_neg (Int.cast_lt_zero.mpr hx₀)] at hx'
      have hxi : (x:ℝ) ≤ i := neg_le_neg_iff.mp ((neg_le_abs _).trans hx'.le)
      obtain ⟨r,p,hr,hp,hle⟩ := exchange_scores h hn hy (Int.cast_le.mp hxi) hw hq
      exact ⟨p,r,hp,hr,by linarith only [hle]⟩
  refine ⟨p,hp,?_⟩
  rw [repin,he]
  linarith only [hle,(evolve_output h hn hd t P y).1 x r hr]

lemma beyond_distance {i y : ℤ} {B H D l z : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hl : H ≤ l) (hD : 0 < D) (hz : 1 ≤ z)
    (hy : 8*B+32*(z*D) ≤ |(y:ℝ)| * H) (hi : |(i:ℝ)-y| ≤ (4*z)*(D/l)) :
    |(i:ℝ)| ≤ 2*|(y:ℝ)| ∧ |(y:ℝ)| * H ≤ |(i:ℝ)| * l + 4*z*D := by
  have hl' := hH.trans_le hl
  rw [← mul_div_assoc,le_div_iff₀ hl'] at hi
  have hs := mul_le_mul_of_nonneg_left hl (abs_nonneg (y:ℝ))
  have hh := mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub (i:ℝ) y) hl'.le
  have hu' : |(|(i:ℝ)|-|(y:ℝ)|)*l| ≤ 4*z*D := by
    rw [abs_mul,abs_of_pos hl']
    exact hh.trans hi
  have hu := abs_le.mp hu'
  constructor
  · apply (mul_le_mul_iff_left₀ hl').mp
    linarith only [hu.2,hB,hy,hs,mul_pos (zero_lt_one.trans_le hz) hD]
  · linarith only [hu.1,hs]

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {y : ℤ} {t l D z c C : ℝ}

def probeFailure (X : Diagram Ω) (t l D z : ℝ) (y : ℤ) : Set Ω :=
  X.excess t l D z {0} ∪
    ({ω | z*D < t*X.speed 0 - X.score 0 t 0 y ω} ∪
      {ω | ∃ i : ℤ, X.HasScore 0 t 0 i y ω (X.score 0 t 0 y ω) ∧
        (4*z)*(D/l) < |(i:ℝ)-y-0*t|})

lemma probeFailure_bound (h : LineInput.{v}) (htail : X.Tails c C t l D)
    (ht : 0 ≤ t) (hl : 0 < l) (hD : 0 < D) (hz : 1 ≤ z) (y : ℤ) :
    X.law.real (probeFailure X t l D z y) ≤ 4*C*Real.exp (-c*z) := by
  have he := (htail z hz).1 {0} (by
    rintro i (rfl : i = 0) j (rfl : j = 0)
    rw [sub_self,abs_zero]
    exact (div_pos hD hl).le)
  have hs := winner_shortfall h htail ht hz y
  have hw := winner_tail h htail hl ht hD hz y
  refine (measureReal_union_le _ _).trans ((add_le_add he
    ((measureReal_union_le _ _).trans (add_le_add hs hw))).trans_eq ?_)
  ring

lemma beyond_output {P : Profile ℝ} {ω : Ω} {H B : ℝ}
    (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (_ht : 0 ≤ t) (hB : 0 < B) (hH : 0 < H) (hl : H ≤ l) (hD : 0 < D) (hz : 1 ≤ z)
    (hy : 8*B+32*(z*D) ≤ |(y:ℝ)| * H) (hb : (P,ω) ∈ beyond X t y)
    (hf : ω ∉ probeFailure X t l D z y) :
    B + (1/8)*|(y:ℝ)| * H < repin (X.evolve t P ω) y := by
  obtain ⟨i,hi⟩ := score_winner hn hd 0 t 0 y
  have hc : |(i:ℝ)-y| ≤ (4*z)*(D/l) := by
    apply le_of_not_gt
    intro hfar
    exact hf (.inr (.inr ⟨i,hi,by simpa only [zero_mul,sub_zero] using hfar⟩))
  obtain ⟨hi',hs⟩ := beyond_distance hB hH hl hD hz hy hc
  obtain ⟨p,hp,hp'⟩ := beyond_exchange h hn hd hb hi' hi
  have he : p - t*X.speed 0 + (l/2)*|(i:ℝ)| ≤ z*D := by
    apply le_of_not_gt
    intro hbig
    exact hf (.inl ⟨0,rfl,i,p,hp,
      by simpa only [Int.cast_zero,sub_zero] using hbig⟩)
  have hw : t*X.speed 0 - X.score 0 t 0 y ω ≤ z*D :=
    le_of_not_gt fun hsmall => hf (.inr (.inl hsmall))
  linarith only [hs,he,hw,hy,hp',hB,mul_pos (zero_lt_one.trans_le hz) hD]

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

lemma probe_output (G : X.GapSetup ν cap) {n : ℕ} (y : ℤ) {η : ℝ}
    (hp : ν.real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    (ν.prod X.law).real {u | Y.B n + (1/8)*|(y:ℝ)| * Y.H n < Y.out n u y} ≤
      η + ν.real {P | 1/8 < |Y.S n P|} := by
  have hν := G.limit.1
  have hl : HasLaw (Y.out n) ν (ν.prod X.law) := (G.inv.2 (Y.time n)
    (zero_le_one.trans (Y.one n))).1
  have he := hl.measureReal_eq (show MeasurableSet
    {P : Profile ℝ | Y.B n + (1/8)*|(y:ℝ)| * Y.H n < P y} from
    measurableSet_lt measurable_const (measurable_pi_apply y))
  refine he.trans_le ((measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hp le_rfl)))
  intro P hP
  change Y.B n + (1/8)*|(y:ℝ)| * Y.H n < P y at hP
  refine or_iff_not_imp_right.mpr fun hs => ?_
  have hs' : |Y.S n P| ≤ 1/8 := le_of_not_gt hs
  have hH := (G.H_pos (Y.one n)).le
  have hu : Y.affine n P y ≤ (1/8)*|(y:ℝ)| * Y.H n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)) hH
  change 1*Y.B n < |P y - Y.affine n P y|
  exact (show 1*Y.B n < P y - Y.affine n P y by linarith only [hP,hu]).trans_le
    (le_abs_self _)

include G in
lemma beyond_bound {n : ℕ} {l D z η : ℝ} (hz : 1 ≤ z)
    (hl : Y.H n ≤ l) (hD : 0 < D) (htail : X.Tails G.k G.K (Y.time n) l D)
    (y : ℤ) (hy : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n)
    (hp : ν.real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    (ν.prod X.law).real (beyond X (Y.time n) y) ≤
      4*G.K*Real.exp (-G.k*z) + (η + ν.real {P | 1/8 < |Y.S n P|}) := by
  have hν := G.limit.1
  have ht := zero_le_one.trans (Y.one n)
  have hH := G.H_pos (Y.one n)
  have hf := probeFailure_bound G.line htail ht (hH.trans_le hl) hD hz y
  have hf' : (ν.prod X.law).real (univ ×ˢ probeFailure X (Y.time n) l D z y) ≤
      4*G.K*Real.exp (-G.k*z) := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
    exact hf
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hf' (Y.probe_output G y hp)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.kernel.1] with u hu
  intro hb
  refine or_iff_not_imp_left.mpr fun hs => ?_
  exact beyond_output G.line hu.1 hu.2 ht (G.B_pos (Y.one n)) hH hl hD hz hy
    (show (u.1,u.2) ∈ beyond X (Y.time n) y from hb) (fun h => hs ⟨mem_univ _,h⟩)

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private lemma choose_probe {k ε : ℝ} (hk : 0 < k) (K : ℝ) (he : 0 < ε) :
    ∃ z : ℝ, 1 ≤ z ∧ 4*K*Real.exp (-k*z) ≤ ε/4 := by
  let z := max 1 ((16*K/ε)/k)
  have hz : 16*K/ε ≤ k*z := (div_le_iff₀' hk).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [(div_le_iff₀ he).mp hz,mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (k*z)) he.le,he]

private lemma two_sides {t r : ℝ} {y : ℤ} (hy : 0 < y) (hr : |(y:ℝ)| ≤ r) :
    {u : Profile ℝ × Ω | ∃ (i : ℤ) (q : ℝ), X.HasScore 0 t 0 i 0 u.2 q ∧
      X.evolve t u.1 u.2 0 = u.1 i + q ∧ 2*r < |(i:ℝ)|} ⊆
      beyond X t y ∪ beyond X t (-y) := by
  rintro u ⟨i,q,hi,hq,hfar⟩
  have h : 2*|(y:ℝ)| < |(i:ℝ)| := (mul_le_mul_of_nonneg_left hr zero_le_two).trans_lt hfar
  rcases lt_trichotomy 0 i with hpos|rfl|hneg
  · exact .inl ⟨i,q,hi,hq,h,.inl ⟨hy,hpos⟩⟩
  · rw [Int.cast_zero,abs_zero] at h
    exact (not_lt_of_ge (by positivity) h).elim
  · exact .inr ⟨i,q,hi,hq,by simpa only [Int.cast_neg,abs_neg] using h,
      .inr ⟨neg_neg_of_pos hy,hneg⟩⟩

lemma winner_tight (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop,
      (ν.prod X.law).real {u | ∃ (i : ℤ) (q : ℝ),
        X.HasScore 0 (Y.time n) 0 i 0 u.2 q ∧
        X.evolve (Y.time n) u.1 u.2 0 = u.1 i + q ∧ A*Y.W n < |(i:ℝ)|} ≤
      ε + 2*ν.real {P | 1/8 < |Y.S n P|} := by
  have hν := G.limit.1
  obtain ⟨z,hz,hz'⟩ := choose_probe G.hk G.K he
  obtain ⟨m,hm⟩ := exists_nat_gt (16+64*z*G.scale)
  have hz₀ := zero_lt_one.trans_le hz
  have hm₁ : 1 ≤ (m:ℝ) := by linarith only [hm,mul_pos hz₀ G.hscale]
  refine ⟨2*(m:ℝ),by linarith only [hm₁],?_⟩
  filter_upwards [Y.point_small hm₁ zero_lt_one (show 0 < ε/4 by positivity) G] with n hp
  obtain ⟨y,hy,hy'⟩ := Y.time_site G hm₁ n
  have hB := G.B_pos (Y.one n)
  have hy₀ : 0 < y := by
    have h : 0 < (m:ℝ)/2*Y.B n := by positivity
    exact Int.cast_pos.mp (pos_of_mul_pos_left (h.trans_le hy') (G.H_pos (Y.one n)).le)
  let D := Y.B n
  have hD : 0 < D := hB
  have hl : Y.H n ≤ Y.H n := le_rfl
  have htail := G.tails (Y.one n)
  have hsite : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n := by
    rw [abs_of_pos (Int.cast_pos.mpr hy₀)]
    have hu : D ≤ G.scale*Y.B n := le_mul_of_one_le_left hB.le (le_max_left _ _)
    refine le_trans ?_ hy'
    linarith only [mul_le_mul_of_nonneg_left hu hz₀.le,mul_le_mul_of_nonneg_right hm.le hB.le]
  have hr := Y.beyond_bound G hz hl hD htail y hsite (hp y hy)
  have hleft := Y.beyond_bound G hz hl hD htail (-y)
    (by simpa only [Int.cast_neg,abs_neg] using hsite)
    (hp (-y) (by simpa only [Int.cast_neg,abs_neg] using hy))
  simp only [mul_assoc 2 (m:ℝ)]
  refine (measureReal_mono (two_sides hy₀ hy)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hr hleft).trans ?_))
  linarith only [hz']

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {n : ℕ} {A β : ℝ}

include G in
private lemma profile_upper {P : Profile ℝ} {i : ℤ}
    (hb : 0 < β) (hA : β*A ≤ 1/32) (hs : |Y.S n P| ≤ β)
    (hh : P ∉ Y.high n A (1/32)) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    P i ≤ (1/16)*Y.B n := by
  have hd : P i - Y.affine n P i ≤ (1/32)*Y.B n :=
    le_of_not_gt (fun h => hh ⟨i,hi,h⟩)
  have hH : 0 ≤ Y.H n := (G.H_pos (Y.one n)).le
  have ha : Y.affine n P i ≤ (1/32)*Y.B n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs hi (abs_nonneg _) hb.le) hH).trans ?_
    rw [← mul_assoc β A,mul_assoc (β*A),Y.WH G n]
    exact mul_le_mul_of_nonneg_right hA (G.B_pos (Y.one n)).le
  linarith only [hd,ha]

include G in
lemma low_flat_cost (n : ℕ) (hb : 0 < β) (hA : β*A ≤ 1/32) :
    X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n} ≤
      (ν.prod X.law).real {z | ∃ (i : ℤ) (q : ℝ), X.HasScore 0 (Y.time n) 0 i 0 z.2 q ∧
        X.evolve (Y.time n) z.1 z.2 0 = z.1 i + q ∧ A*Y.W n < |(i:ℝ)|} +
      ((ν.prod X.law).real {z | Y.gain n z < -((1/16)*Y.B n)} +
        (ν.real (Y.high n A (1/32)) + ν.real {P | β < |Y.S n P|})) := by
  have hν := G.limit.1
  let F := {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n}
  let U := Y.high n A (1/32) ∪ {P | β < |Y.S n P|}
  have hF : (ν.prod X.law).real (univ ×ˢ F) = X.law.real F := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  have hU : (ν.prod X.law).real (U ×ˢ univ) ≤
      ν.real (Y.high n A (1/32)) + ν.real {P | β < |Y.S n P|} := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact measureReal_union_le _ _
  refine hF.symm.trans_le (le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl hU)))))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hp : ∀ᵐ z ∂ν.prod X.law, z.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae G.limit.2
  filter_upwards [hp,Measure.quasiMeasurePreserving_snd.ae G.kernel.1] with z hz hn hf
  obtain ⟨i,q,hq,he⟩ := (evolve_output G.line hn.1 hn.2 (Y.time n) z.1 0).2
  refine or_iff_not_imp_left.mpr fun hfar => or_iff_not_imp_right.mpr fun hbad => ?_
  have hi : |(i:ℝ)| ≤ A*Y.W n := le_of_not_gt fun h => hfar ⟨i,q,hq,he,h⟩
  have hu : z.1 ∉ U := fun h => hbad ⟨h,mem_univ _⟩
  have hs : |Y.S n z.1| ≤ β := le_of_not_gt fun h => hu (.inr h)
  have hpi := Y.profile_upper G hb hA hs (fun h => hu (.inl h)) hi
  have hflat : X.score 0 (Y.time n) 0 0 z.2 < Y.time n*X.speed 0 - (1/8)*Y.B n := hf.2
  change X.evolve (Y.time n) z.1 z.2 0 - z.1 0 - Y.time n*X.speed 0 < -((1/16)*Y.B n)
  rw [he,hz]
  linarith only [hpi,hflat,hq.le_score hn.1 hn.2]

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma nonzero (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (ν.prod X.law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ)
    (hf : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n}) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, 2*β ≤ ν.real {P | β < |Y.S n P|} := by
  have hν := G.limit.1
  obtain ⟨d,hd,hflat⟩ := hf
  have hη : 0 < d/6 := by positivity
  obtain ⟨A,hA,ht⟩ := Y.winner_tight G hη
  have ha := zero_lt_one.trans_le hA
  let β := min (1/8) (min ((1/32)/A) (d/12))
  have hb : 0 < β := by unfold β; positivity
  have hb₁ : β ≤ 1/8 := min_le_left _ _
  have hb₂ : β*A ≤ 1/32 := (le_div_iff₀ ha).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : β ≤ d/12 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,hb,?_⟩
  filter_upwards [hflat,ht,Y.uniform_upper G hA (show (0:ℝ) < 1/32 by norm_num) hη,
    hl (1/16) (by norm_num) _ hη] with n hf' ht' hu hl'
  have hs : ν.real {P | 1/8 < |Y.S n P|} ≤ ν.real {P | β < |Y.S n P|} :=
    measureReal_mono fun _ h => hb₁.trans_lt h
  have he := hf'.trans ((Y.low_flat_cost G n hb hb₂).trans
    (add_le_add ht' (add_le_add hl' (add_le_add hu le_rfl))))
  linarith only [hb₃,he,hs]

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
