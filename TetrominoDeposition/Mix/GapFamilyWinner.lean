/-
Le Chen. The winner is tight and the fitted slope does not vanish along a
sequence of diagrams. The proofs are those of the library at one diagram; the diagram, its
limit and its clocks now depend on the index of the sequence. Book, Chapter 14,
L:power-record-slope. First text generated from GapStationaryWinnerPoint, GapStationaryWinner,
GapNonzeroCost, GapNonzero.
-/
module

public import TetrominoDeposition.Mix.GapFamilyLower
public import TetrominoDeposition.Ages.GapNonzero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.GapFamily

open Ages Ages.Diagram Graphical Cell
open Ages.Diagram.GapRow (beyond probeFailure probeFailure_bound beyond_output)

universe v

section
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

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

end

variable {cap t s b D δ ε η A β u M : ℝ} {n k : ℕ} {i : ℤ} {pos : Bool} (Y : GapFamily.{v} cap)

lemma probe_output {n : ℕ} (y : ℤ) {η : ℝ}
    (hp : (Y.ν n).real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    ((Y.ν n).prod (Y.X n).law).real {u | Y.B n + (1/8)*|(y:ℝ)| * Y.H n < Y.out n u y} ≤
      η + (Y.ν n).real {P | 1/8 < |Y.S n P|} := by
  have hl : HasLaw (Y.out n) (Y.ν n) ((Y.ν n).prod (Y.X n).law) := ((Y.G n).inv.2 (Y.time n)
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
  have hH := ((Y.G n).H_pos (Y.one n)).le
  have hu : Y.affine n P y ≤ (1/8)*|(y:ℝ)| * Y.H n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)) hH
  change 1*Y.B n < |P y - Y.affine n P y|
  exact (show 1*Y.B n < P y - Y.affine n P y by linarith only [hP,hu]).trans_le
    (le_abs_self _)

lemma beyond_bound {n : ℕ} {l D z η : ℝ} (hz : 1 ≤ z)
    (hl : Y.H n ≤ l) (hD : 0 < D) (htail : (Y.X n).Tails Y.num.k Y.num.K 0 (Y.time n) l D 0)
    (y : ℤ) (hy : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n)
    (hp : (Y.ν n).real {P | 1*Y.B n < |Y.dev n P y|} ≤ η) :
    ((Y.ν n).prod (Y.X n).law).real (beyond (Y.X n) (Y.time n) y) ≤
      4*Y.num.K*Real.exp (-Y.num.k*z) + (η + (Y.ν n).real {P | 1/8 < |Y.S n P|}) := by
  have ht := zero_le_one.trans (Y.one n)
  have hH := (Y.G n).H_pos (Y.one n)
  have hf := probeFailure_bound (Y.G n).line htail ht (hH.trans_le hl) hD hz y
  have hf' : ((Y.ν n).prod (Y.X n).law).real (univ ×ˢ probeFailure (Y.X n) (Y.time n) l D z y) ≤
      4*Y.num.K*Real.exp (-Y.num.k*z) := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
    exact hf
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hf' (Y.probe_output y hp)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Y.G n).kernel.1] with u hu
  intro hb
  refine or_iff_not_imp_left.mpr fun hs => ?_
  exact beyond_output (Y.G n).line hu.1 hu.2 ht ((Y.G n).B_pos (Y.one n)) hH hl hD hz hy
    (show (u.1,u.2) ∈ beyond (Y.X n) (Y.time n) y from hb) (fun h => hs ⟨mem_univ _,h⟩)

private lemma choose_probe {k ε : ℝ} (hk : 0 < k) (K : ℝ) (he : 0 < ε) :
    ∃ z : ℝ, 1 ≤ z ∧ 4*K*Real.exp (-k*z) ≤ ε/4 := by
  let z := max 1 ((16*K/ε)/k)
  have hz : 16*K/ε ≤ k*z := (div_le_iff₀' hk).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [(div_le_iff₀ he).mp hz,mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (k*z)) he.le,he]

lemma winner_tight {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop,
      ((Y.ν n).prod (Y.X n).law).real {u | ∃ (i : ℤ) (q : ℝ),
        (Y.X n).HasScore 0 (Y.time n) 0 i 0 u.2 q ∧
        (Y.X n).evolve (Y.time n) u.1 u.2 0 = u.1 i + q ∧ A*Y.W n < |(i:ℝ)|} ≤
      ε + 2*(Y.ν n).real {P | 1/8 < |Y.S n P|} := by
  obtain ⟨z,hz,hz'⟩ := choose_probe Y.num.hk Y.num.K he
  obtain ⟨m,hm⟩ := exists_nat_gt (16+64*z*Y.num.K)
  have hz₀ := zero_lt_one.trans_le hz
  have hm₁ : 1 ≤ (m:ℝ) := by linarith only [hm,mul_pos hz₀ Y.num.hK]
  refine ⟨2*(m:ℝ),by linarith only [hm₁],?_⟩
  filter_upwards [Y.point_small hm₁ zero_lt_one (show 0 < ε/4 by positivity)] with n hp
  obtain ⟨y,hy,hy'⟩ := Y.time_site hm₁ n
  have hB := (Y.G n).B_pos (Y.one n)
  have hy₀ : 0 < y := by
    have h : 0 < (m:ℝ)/2*Y.B n := by positivity
    exact Int.cast_pos.mp (pos_of_mul_pos_left (h.trans_le hy') ((Y.G n).H_pos (Y.one n)).le)
  obtain ⟨l,D,_,hD,hl,_,hD',_,htail,_⟩ :=
    flat_terminal (Y.G n).scores (Y.G n).ha (Y.G n).horizons (Y.one n)
  have hsite : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n := by
    rw [abs_of_pos (Int.cast_pos.mpr hy₀)]
    have hu : D ≤ Y.num.K*Y.B n := hD'
    refine le_trans ?_ hy'
    linarith only [mul_le_mul_of_nonneg_left hu hz₀.le,mul_le_mul_of_nonneg_right hm.le hB.le]
  have hr := Y.beyond_bound hz hl hD htail y hsite (hp y hy)
  have hleft := Y.beyond_bound hz hl hD htail (-y)
    (by simpa only [Int.cast_neg,abs_neg] using hsite)
    (hp (-y) (by simpa only [Int.cast_neg,abs_neg] using hy))
  simp only [mul_assoc 2 (m:ℝ)]
  refine (measureReal_mono (two_sides hy₀ hy)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hr hleft).trans ?_))
  linarith only [hz']

private lemma profile_upper {P : Profile ℝ} {i : ℤ}
    (hb : 0 < β) (hA : β*A ≤ 1/32) (hs : |Y.S n P| ≤ β)
    (hh : P ∉ Y.high n A (1/32)) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    P i ≤ (1/16)*Y.B n := by
  have hd : P i - Y.affine n P i ≤ (1/32)*Y.B n :=
    le_of_not_gt (fun h => hh ⟨i,hi,h⟩)
  have hH : 0 ≤ Y.H n := ((Y.G n).H_pos (Y.one n)).le
  have ha : Y.affine n P i ≤ (1/32)*Y.B n := by
    refine (le_abs_self _).trans ?_
    rw [affine,abs_mul,abs_mul,abs_of_nonneg hH]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs hi (abs_nonneg _) hb.le) hH).trans ?_
    rw [← mul_assoc β A,mul_assoc (β*A),Y.WH n]
    exact mul_le_mul_of_nonneg_right hA ((Y.G n).B_pos (Y.one n)).le
  linarith only [hd,ha]

lemma low_flat_cost (n : ℕ) (hb : 0 < β) (hA : β*A ≤ 1/32) :
    (Y.X n).law.real {ω | (Y.X n).score 0 (Y.time n) 0 0 ω < Y.time n*(Y.X n).speed 0 - (1/8)*Y.B n} ≤
      ((Y.ν n).prod (Y.X n).law).real {z | ∃ (i : ℤ) (q : ℝ), (Y.X n).HasScore 0 (Y.time n) 0 i 0 z.2 q ∧
        (Y.X n).evolve (Y.time n) z.1 z.2 0 = z.1 i + q ∧ A*Y.W n < |(i:ℝ)|} +
      (((Y.ν n).prod (Y.X n).law).real {z | Y.gain n z < -((1/16)*Y.B n)} +
        ((Y.ν n).real (Y.high n A (1/32)) + (Y.ν n).real {P | β < |Y.S n P|})) := by
  let F := {ω | (Y.X n).score 0 (Y.time n) 0 0 ω < Y.time n*(Y.X n).speed 0 - (1/8)*Y.B n}
  let U := Y.high n A (1/32) ∪ {P | β < |Y.S n P|}
  have hF : ((Y.ν n).prod (Y.X n).law).real (univ ×ˢ F) = (Y.X n).law.real F := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  have hU : ((Y.ν n).prod (Y.X n).law).real (U ×ˢ univ) ≤
      (Y.ν n).real (Y.high n A (1/32)) + (Y.ν n).real {P | β < |Y.S n P|} := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact measureReal_union_le _ _
  refine hF.symm.trans_le (le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl hU)))))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hp : ∀ᵐ z ∂(Y.ν n).prod (Y.X n).law, z.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae (Y.G n).limit.2.1
  filter_upwards [hp,Measure.quasiMeasurePreserving_snd.ae (Y.G n).kernel.1] with z hz hn hf
  obtain ⟨i,q,hq,he⟩ := (evolve_output (Y.G n).line hn.1 hn.2 (Y.time n) z.1 0).2
  refine or_iff_not_imp_left.mpr fun hfar => or_iff_not_imp_right.mpr fun hbad => ?_
  have hi : |(i:ℝ)| ≤ A*Y.W n := le_of_not_gt fun h => hfar ⟨i,q,hq,he,h⟩
  have hu : z.1 ∉ U := fun h => hbad ⟨h,mem_univ _⟩
  have hs : |Y.S n z.1| ≤ β := le_of_not_gt fun h => hu (.inr h)
  have hpi := Y.profile_upper hb hA hs (fun h => hu (.inl h)) hi
  have hflat : (Y.X n).score 0 (Y.time n) 0 0 z.2 < Y.time n*(Y.X n).speed 0 - (1/8)*Y.B n := hf.2
  change (Y.X n).evolve (Y.time n) z.1 z.2 0 - z.1 0 - Y.time n*(Y.X n).speed 0 < -((1/16)*Y.B n)
  rw [he,hz]
  linarith only [hpi,hflat,hq.le_score hn.1 hn.2]

lemma nonzero
    (hl : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ((Y.ν n).prod (Y.X n).law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ)
    (hf : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ (Y.X n).law.real {ω | (Y.X n).score 0 (Y.time n) 0 0 ω < Y.time n*(Y.X n).speed 0 - (1/8)*Y.B n}) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, 2*β ≤ (Y.ν n).real {P | β < |Y.S n P|} := by
  obtain ⟨d,hd,hflat⟩ := hf
  have hη : 0 < d/6 := by positivity
  obtain ⟨A,hA,ht⟩ := Y.winner_tight hη
  have ha := zero_lt_one.trans_le hA
  let β := min (1/8) (min ((1/32)/A) (d/12))
  have hb : 0 < β := by unfold β; positivity
  have hb₁ : β ≤ 1/8 := min_le_left _ _
  have hb₂ : β*A ≤ 1/32 := (le_div_iff₀ ha).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : β ≤ d/12 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,hb,?_⟩
  filter_upwards [hflat,ht,Y.uniform_upper hA (show (0:ℝ) < 1/32 by norm_num) hη,
    hl (1/16) (by norm_num) _ hη] with n hf' ht' hu hl'
  have hs : (Y.ν n).real {P | 1/8 < |Y.S n P|} ≤ (Y.ν n).real {P | β < |Y.S n P|} :=
    measureReal_mono fun _ h => hb₁.trans_lt h
  have he := hf'.trans ((Y.low_flat_cost n hb hb₂).trans
    (add_le_add ht' (add_le_add hl' (add_le_add hu le_rfl))))
  linarith only [hb₃,he,hs]

end TetrominoDeposition.Mix.GapFamily
