/-
Le Chen. The penalty of long steps and the flat deficit along a sequence
of diagrams. The proofs are those of the library at one diagram; the diagram, its limit and
its clocks now depend on the index of the sequence. Book, Chapter 14, L:power-record-slope.
First text generated from GapPenaltyDef, GapFitSign, GapFlatMoment, GapFlatNegative,
GapFlatUpper, GapFlatDeficit, GapMirror, GapPenaltyFiber, GapPin, GapUpper, GapPenalty.
-/
module

public import TetrominoDeposition.Mix.GapFamilyLower
public import TetrominoDeposition.Ages.GapPenalty
public import TetrominoDeposition.Ages.GapFlatDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.GapFamily

open Ages Ages.Diagram Graphical Cell

universe v

section
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

private def reversed (X : Diagram Ω) : Diagram Ω :=
  { X with
    N := reflectCounts ∘ X.N
    B := reflectBits ∘ X.B
    clocks := reflect_inputs X.clocks }

private lemma mirror_law (X : Diagram Ω) (ν : Measure (Profile ℝ)) (t : ℝ) :
    IdentDistrib (fun z : Profile ℝ × Ω =>
      (reversed X).evolve t z.1 z.2 0 - z.1 0 - t*X.speed 0)
      (X.current t 0) (ν.prod X.law) (ν.prod X.law) := by
  have hr := (spatial_record_law X.clocks).comp
    (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
  have hd : IdentDistrib
      (Prod.map (id : Profile ℝ → Profile ℝ) (fun ω =>
        (reflectCounts (X.N ω),marks (reflectBits (X.B ω)))))
      (Prod.map id (fun ω => (X.N ω,marks (X.B ω))))
      (ν.prod X.law) (ν.prod X.law) := by
    refine ⟨hid.prodMap hr.aemeasurable_fst,hid.prodMap hr.aemeasurable_snd,?_⟩
    simp only [comp_def] at hr
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_fst,
      ← Measure.map_prod_map_of_aemeasurable _ _ hid hr.aemeasurable_snd,hr.map_eq]
  have hm : Measurable (fun z => X.profileFlow t 0 z - z.1 0 - t*X.speed 0) :=
    ((X.profileFlow_measurable t 0).sub measurable_fst.eval).sub measurable_const
  exact hd.comp hm

private lemma mirror_score {ω : Ω} {t q : ℝ} {x : ℤ} (hp : X.HasScore 0 t 0 x 0 ω q) :
    (reversed X).HasScore 0 t 0 (-x) 0 ω q := by
  obtain ⟨k,hk,rfl⟩ := hp
  refine ⟨k,?_,?_⟩
  · change passage (reflectCounts (X.N ω)) (marks (reflectBits (X.B ω)))
      (X.slab 0 t).val.1 (X.slab 0 t).val.2 (-x) 0 = ↑k
    rw [reflect_passage,neg_neg,neg_zero]
    exact hk
  · simp only [zero_mul,add_zero]
    rfl

end

variable {cap t s b D δ ε η A β u M : ℝ} {n k : ℕ} {i : ℤ} {pos : Bool} (Y : GapFamily.{v} cap)

def Penalty (β : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop, ∀ a : ℝ, 0 ≤ a →
      (Y.X n).law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
        ∃ q, (Y.X n).HasScore a (Y.time n) 0 x y ω q ∧
          Y.time n*(Y.X n).speed 0 + ε*Y.B n - β*Y.H n*|(x:ℝ)-y| < q} ≤ δ

def signSet (n : ℕ) (β : ℝ) (pos : Bool) : Set (Profile ℝ) :=
  {P | if pos then β < Y.S n P else Y.S n P < -β}

lemma sign_exists (hs : 2*β ≤ (Y.ν n).real {P | β < |Y.S n P|}) :
    ∃ pos : Bool, β ≤ (Y.ν n).real (Y.signSet n β pos) := by
  have hu : {P | β < |Y.S n P|} ⊆ Y.signSet n β true ∪ Y.signSet n β false := by
    intro P h
    change β < |Y.S n P| at h
    rcases lt_abs.mp h with hn|hn
    · exact Or.inl hn
    right
    change Y.S n P < -β
    linarith only [hn]
  have he := hs.trans ((measureReal_mono hu).trans (measureReal_union_le _ _))
  rcases le_or_gt β ((Y.ν n).real (Y.signSet n β true)) with h|h
  · exact ⟨true,h⟩
  exact ⟨false,by linarith only [he,h]⟩

lemma sign_le {P : Profile ℝ} {x y : ℤ} (hs : P ∈ Y.signSet n β pos)
    (h : if pos then y ≤ x else x ≤ y) :
    β*Y.H n*|(x:ℝ)-y| ≤ Y.S n P*((x:ℝ)-y)*Y.H n := by
  have hH : 0 < Y.H n := (Y.G n).H_pos (Y.one n)
  cases pos
  · have hxy : (x:ℝ)-y ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonpos hxy,mul_right_comm β,mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right
      (show Y.S n P < -β from hs).le hxy) hH.le
  · have hxy : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonneg hxy,mul_right_comm β]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show β < Y.S n P from hs).le hxy) hH.le

def penaltyLevel (n : ℕ) (β ε d : ℝ) := Y.time n*(Y.X n).speed 0 + ε*Y.B n - β*Y.H n*d

def costly (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × (Y.Ω n)) :=
  Y.testBad n A (ε/4) δ ∪ {z | ε/4*Y.B n < Y.gain n z}

def flat (n : ℕ) (ω : (Y.Ω n)) := (Y.X n).score 0 (Y.time n) 0 0 ω - Y.time n*(Y.X n).speed 0

lemma flat_integrable (n : ℕ) : Integrable (Y.flat n) (Y.X n).law :=
  ((Y.X n).score_integrable (Y.G n).line 0 _ 0 0).sub (integrable_const _)

lemma flat_second :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Integrable (fun ω => Y.flat n ω ^ 2) (Y.X n).law ∧
      (∫ ω, Y.flat n ω ^ 2 ∂(Y.X n).law) ≤ (C*Y.B n)^2 := by
  refine ⟨tailMomentConstant Y.num.k (2*Y.num.K)*Y.num.K,
    mul_pos (tailMomentConstant_pos _ _) Y.num.hK,?_⟩
  intro n
  have hB := mul_pos Y.num.hK ((Y.G n).B_pos (Y.one n))
  have ht (z : ℝ) (hz : 1 ≤ z) :
      (Y.X n).law.real {ω | z*(Y.num.K*Y.B n) < |Y.flat n ω|} ≤ 2*Y.num.K*Real.exp (-Y.num.k*z) := by
    have h := (Y.G n).box_max_tail (Y.one n) {0} (Finset.singleton_nonempty _)
      (by
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj,sub_self]
        exact ((Y.G n).W_pos (Y.one n)).le) z hz
    simpa only [boxMax,Finset.sup'_singleton,flat,abs_div,abs_of_pos hB,lt_div_iff₀ hB] using h
  obtain ⟨_,hi,_,hu⟩ := tail_moments (Y.flat_integrable n).abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) Y.num.hk hB ht
  rw [mul_assoc _ Y.num.K]
  simpa only [sq_abs] using And.intro hi hu

lemma short_large (n : ℕ) (hb : 2 ≤ Y.B n) :
    Y.B n/4 ≤ ∫ ω, (Y.X n).shortfall 0 (Y.time n) ω ∂(Y.X n).law := by
  have hu := (Y.G n).zero_band.trans (le_add_of_nonneg_right zero_le_one)
  have hs := flat_fluct_short (Y.G n).line
    ((((Y.G n).scores.1 0 hu).1 _ (zero_le_one.trans (Y.one n))).2.1)
  have hr : Y.B n = 1 + (Y.X n).fluct (Y.time n) 0 := Y.record n
  linarith only [hr,hb,hs]

lemma flat_negative :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ (Y.X n).law.real {ω | (Y.X n).score 0 (Y.time n) 0 0 ω < Y.time n*(Y.X n).speed 0 - (1/8)*Y.B n} := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second
  refine ⟨4*(1/(112*C))^2,by positivity,?_⟩
  filter_upwards [Y.B_grow.eventually (eventually_ge_atTop 2)] with n hn
  refine le_of_not_gt fun h => ?_
  have hi : Integrable (fun ω => (-Y.flat n ω)^2) (Y.X n).law := by
    simpa only [neg_sq] using (hu n).1
  have he : (∫ ω, (-Y.flat n ω)^2 ∂(Y.X n).law) ≤ (C*Y.B n)^2 := by
    simpa only [neg_sq] using (hu n).2
  have hp : (Y.X n).law.real {ω | (1/8)*Y.B n < -Y.flat n ω} ≤ 4*(1/(112*C))^2 := by
    refine le_trans (measureReal_mono ?_) h.le
    intro ω hω
    change (1/8)*Y.B n < -((Y.X n).score 0 (Y.time n) 0 0 ω - Y.time n*(Y.X n).speed 0) at hω
    rw [neg_sub] at hω
    exact lt_sub_comm.mp hω
  have h₁ := gap_part hC ((Y.G n).B_pos (Y.one n)) (Y.flat_integrable n).neg hi he hp
  simp only [Pi.neg_apply,flat,neg_sub] at h₁
  have h₂ := Y.short_large n hn
  unfold shortfall at h₂
  linarith only [h₁,h₂,hn]

lemma flat_upper {β : ℝ}
    (hb : 0 < β) (hp : Y.Penalty β) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (Y.X n).law.real {ω | (1/8)*Y.B n < Y.flat n ω} ≤ δ := by
  let z := max 1 (Y.num.D/(δ/2)/Y.num.d)
  have hz : 1 ≤ z := le_max_left _ _
  have he : Y.num.D*Real.exp (-Y.num.d*z) ≤ δ/2 := by
    have hu : Y.num.D/(δ/2) ≤ Y.num.d*z := (div_le_iff₀' Y.num.hd).mp (le_max_right _ _)
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀' (half_pos hδ)).mp
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  let A := max 1 (Y.num.D*z)
  have hA : 1 ≤ A := le_max_left _ _
  filter_upwards [hp A hA (1/8) (by norm_num) _ (half_pos hδ)] with n hn
  obtain ⟨Z,_,hw,_,ht⟩ := (Y.G n).pin_winner (Y.one n)
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add ((ht z hz).trans he) (hn 0 le_rfl)).trans_eq (add_halves δ)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hw] with ω hω hflat
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hW : 0 < Y.W n := (Y.G n).W_pos (Y.one n)
  have hx : |(Z ω:ℝ)| ≤ A*Y.W n :=
    (le_of_not_gt h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le)
  refine ⟨Z ω,0,hx,?_,_,hω,?_⟩
  · rw [Int.cast_zero,abs_zero]
    exact (abs_nonneg _).trans hx
  · have hH : 0 < Y.H n := (Y.G n).H_pos (Y.one n)
    exact (sub_le_self _ (mul_nonneg (mul_pos hb hH).le (abs_nonneg _))).trans_lt
      ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hflat))

lemma flat_mean (n : ℕ) :
    (∫ ω, max (Y.flat n ω) 0 ∂(Y.X n).law) =
      (Y.X n).mean (Y.time n) 0 - Y.time n*(Y.X n).speed 0 +
      ∫ ω, (Y.X n).shortfall 0 (Y.time n) ω ∂(Y.X n).law := by
  have he : (fun ω => max (Y.flat n ω) 0) =
      (fun ω => Y.flat n ω + (Y.X n).shortfall 0 (Y.time n) ω) := by
    funext ω
    unfold flat shortfall
    rw [add_max,add_zero,sub_add_sub_cancel,sub_self,max_comm]
  rw [he,integral_add (Y.flat_integrable n) ((Y.X n).flat_shortfall_integrable (Y.G n).line _)]
  unfold flat
  rw [integral_sub ((Y.X n).score_integrable (Y.G n).line _ _ _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

lemma flat_deficit {β : ℝ} (hb : 0 < β) (hp : Y.Penalty β) :
    ∀ᶠ n in atTop, (Y.X n).mean (Y.time n) 0 ≤ Y.time n*(Y.X n).speed 0 - (1/16)*Y.B n := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second
  have hδ : 0 < 4*(1/(112*C))^2 := by positivity
  filter_upwards [Y.flat_upper hb hp hδ,
    Y.B_grow.eventually (eventually_ge_atTop 2)] with n hn hB
  have hm := gap_part hC ((Y.G n).B_pos (Y.one n)) (Y.flat_integrable n) (hu n).1 (hu n).2 hn
  rw [Y.flat_mean n] at hm
  linarith only [hm,Y.short_large n hB]

lemma mirror (n : ℕ) :
    ∃ J : Profile ℝ × (Y.Ω n) → ℝ, Integrable J ((Y.ν n).prod (Y.X n).law) ∧
      (∫ z, J z ∂((Y.ν n).prod (Y.X n).law)) = 0 ∧
      (∀ u : ℝ, ((Y.ν n).prod (Y.X n).law).real {z | J z < u} = ((Y.ν n).prod (Y.X n).law).real {z | Y.gain n z < u}) ∧
      ∀ᵐ ω ∂(Y.X n).law, ∀ P : Profile ℝ, P 0 = 0 → ∀ x : ℤ, ∀ q,
        (Y.X n).HasScore 0 (Y.time n) 0 x 0 ω q →
        P (-x) + (q - Y.time n * (Y.X n).speed 0) ≤ J (P,ω) := by
  have hd := mirror_law (Y.X n) (Y.ν n) (Y.time n)
  obtain ⟨hi,hm⟩ := ((Y.G n).inv.2 (Y.time n) (zero_le_one.trans (Y.one n))).2 0
  refine ⟨_,hd.integrable_iff.mpr hi,hd.integral_eq.trans hm,fun u => ?_,?_⟩
  · exact congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_Iio (a:=u)))
  · filter_upwards [search_event (reversed (Y.X n)).clocks.1] with ω hω
    intro P hP x q hq
    have hh := (evolve_output (Y.G n).line hω.1 hω.2 (Y.time n) P 0).1 _ _ (mirror_score hq)
    rw [hP,sub_zero,← add_sub_assoc]
    exact sub_le_sub hh le_rfl

lemma penalty_fiber {ω : (Y.Ω n)} (hn : good ((Y.X n).N ω)) (hd : Cell.exactDepth ((Y.X n).N ω))
    (hs : β ≤ (Y.ν n).real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      (Y.ν n).real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2)
    (he : ω ∈ Signs.signed (Y.X n) 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) :
    β/2 ≤ (Y.ν n).real {P | (P,ω) ∈ Y.costly n A ε δ} := by
  obtain ⟨x,y,hx,hy,hxy,q,hq,hq'⟩ := he
  have hu : (Y.ν n).real (Y.signSet n β pos) ≤ (Y.ν n).real {P | ε/4*Y.B n < |Y.dev n P x|} +
      (Y.ν n).real {P | (P,ω) ∈ Y.costly n A ε δ} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(Y.G n).limit.2.1] with P hP hs'
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun hb => ?_
    have ho : Y.out n (P,ω) ∉ Y.high n A (ε/4) := fun ho => hb (Or.inl ho)
    have hc : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ :=
      le_of_not_gt fun h => hb (Or.inr h)
    have ht := Y.path_test n hn hd hP hq hy (le_of_not_gt h) ho hc hdA
    have hm := Y.sign_le hs' hxy
    change ε/4*Y.B n < Y.gain n (P,ω)
    unfold penaltyLevel at hq'
    linarith only [ht,hm,hq']
  linarith only [hs,hu,hp x hx]

lemma penalty_cost (hb : 0 < β) (hs : β ≤ (Y.ν n).real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      (Y.ν n).real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2) :
    β/2 * (Y.X n).law.real (Signs.signed (Y.X n) 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) ≤
      ((Y.ν n).prod (Y.X n).law).real (Y.costly n A ε δ) := by
  refine fiber_right (half_pos hb).le
    (gap_signs_null (Y.G n).kernel le_rfl (zero_le_one.trans (Y.one n)) _ _ _) ?_
  filter_upwards [(Y.G n).kernel.1] with ω hω
  exact Y.penalty_fiber hω.1 hω.2 hs hdA hp

private lemma pin_cutoff {d : ℝ} (hd : 0 < d) (D : ℝ) (hδ : 0 < δ) :
    ∃ z : ℝ, 1 ≤ z ∧ D*Real.exp (-d*z) ≤ δ := by
  let z := max 1 (D/δ/d)
  have hz : D/δ ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀' hδ).mp (hz.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

private lemma symmetric_sites
    {n : ℕ} {A η : ℝ}
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      (Y.ν n).real {P | ε/2*Y.B n < |Y.dev n P i|} ≤ η/2)
    (i : ℤ) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    (Y.ν n).real {P | ε*Y.B n < |P i + P (-i)|} ≤ η := by
  have hm := hp (-i) (by simpa only [Int.cast_neg,abs_neg] using hi)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hp i hi) hm).trans_eq (by ring)))
  intro P h
  have he : P i + P (-i) = Y.dev n P i + Y.dev n P (-i) := by
    rw [dev,dev,affine,affine,Int.cast_neg]
    ring
  have hs := lt_of_lt_of_le h ((congrArg abs he).le.trans (abs_add_le _ _))
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have h₁ : |Y.dev n P i| ≤ ε/2*Y.B n := le_of_not_gt hn
  change ε/2*Y.B n < |Y.dev n P (-i)|
  linarith only [hs,h₁]

lemma pin (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ Z : (Y.Ω n) → ℤ,
      (∀ᵐ ω ∂(Y.X n).law, (Y.X n).HasScore 0 (Y.time n) 0 (Z ω) 0 ω ((Y.X n).score 0 (Y.time n) 0 0 ω)) ∧
      (let p : Profile ℝ × (Y.Ω n) → ℝ := fun z => z.1 (Z z.2) + z.1 (-(Z z.2))
       Integrable p ((Y.ν n).prod (Y.X n).law) ∧ (∫ z, p z ∂(Y.ν n).prod (Y.X n).law) = 0 ∧
       ((Y.ν n).prod (Y.X n).law).real {z | ε*Y.B n < |p z|} ≤ δ) := by
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hδ)
  obtain ⟨z,hz,hz'⟩ := pin_cutoff Y.num.hd Y.num.D (half_pos hδ)
  have hA : 1 ≤ max 1 (Y.num.D*z) := le_max_left _ _
  filter_upwards [Y.point_small hA (half_pos hε) (half_pos hη)] with n hp
  obtain ⟨Z,hm,hw,hi,ht⟩ := (Y.G n).pin_winner (Y.one n)
  obtain ⟨hj,hj'⟩ := (Y.G n).pin_pair_integral hm hi
  refine ⟨Z,hw,hj,hj',?_⟩
  let E := {ω | |(Z ω:ℝ)| ≤ Y.num.D*z*Y.W n}
  have hu : (Y.X n).law.real Eᶜ ≤ δ/2 := by
    refine (measureReal_mono ?_).trans ((ht z hz).trans hz')
    intro ω h
    change Y.num.D*z*Y.W n < |(Z ω:ℝ)|
    exact lt_of_not_ge h
  have hsum : δ/2 + η ≤ δ := by linarith only [show η ≤ δ/2 from min_le_right _ _]
  refine le_trans (fiber_upper (show η ≤ 1 from min_le_left _ _) hη.le hu
    (hj.abs.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := ε*Y.B n))) ?_) hsum
  filter_upwards with ω hω
  exact Y.symmetric_sites hp (Z ω) (le_trans hω
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ((Y.G n).W_pos (Y.one n)).le))

lemma gain_upper (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ((Y.ν n).prod (Y.X n).law).real {z | ε*Y.B n < Y.gain n z} ≤ δ := by
  obtain ⟨C,hC,hF⟩ := Y.flat_second
  obtain ⟨η,hη,hb⟩ := gap_balance.{v} (pow_pos hC 2) he hd
  filter_upwards [Y.pin hη hη,Y.gain_lower hη hη] with n hp hl
  obtain ⟨Z,hw,hi,hm,hs⟩ := hp
  obtain ⟨R,hR,hR',hr,ht⟩ := Y.mirror n
  obtain ⟨hJ,hJ'⟩ := ((Y.G n).inv.2 _ (zero_le_one.trans (Y.one n))).2 0
  let p (z : Profile ℝ × (Y.Ω n)) := z.1 (Z z.2) + z.1 (-(Z z.2))
  have ha : ∀ᵐ z ∂(Y.ν n).prod (Y.X n).law, 2*Y.flat n z.2 ≤ Y.gain n z + R z - p z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Y.G n).limit.2.1,
      Measure.quasiMeasurePreserving_snd.ae (Y.G n).kernel.1,
      Measure.quasiMeasurePreserving_snd.ae hw,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hg hq hu
    have h₁ := (evolve_output (Y.G n).line hg.1 hg.2 (Y.time n) z.1 0).1 _ _ hq
    have h₂ := hu z.1 hz _ _ hq
    simp only [flat,gain,current,p,hz]
    linarith only [h₁,h₂]
  refine hb (J:=Y.gain n) (p:=p) (F:=fun z => Y.flat n z.2) ((Y.G n).B_pos (Y.one n))
    hJ hR hi hJ' hR' hm ((hF n).1.comp_snd (Y.ν n)) ?_ ha hl ((hr _).trans_le hl) hs
  rw [integral_fun_snd (fun ω => Y.flat n ω ^ 2),probReal_univ,one_smul,← mul_pow]
  exact (hF n).2

lemma penalty {β : ℝ} (hb : 0 < β)
    (hs : ∀ᶠ n in atTop, 2*β ≤ (Y.ν n).real {P | β < |Y.S n P|}) : Y.Penalty β := by
  intro A hA ε he δ hd
  have ha := zero_lt_one.trans_le hA
  let η := δ*β/12
  let r := min (ε/4/A) η
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrA : r*A ≤ ε/4 := (le_div_iff₀ ha).mp (min_le_left _ _)
  have he' : 0 < ε/4 := by positivity
  filter_upwards [hs,Y.test_prob hA he' hr hη (min_le_right _ _),
    Y.gain_upper he' hη,Y.point_small hA he' (half_pos hb)] with n hs' ht hu hp
  obtain ⟨pos,hpos⟩ := Y.sign_exists hs'
  have hc : ((Y.ν n).prod (Y.X n).law).real (Y.costly n A ε r) ≤ 2*η+η :=
    (measureReal_union_le _ _).trans (add_le_add ht hu)
  have h := (Y.penalty_cost hb hpos hrA hp).trans hc
  intro a ha'
  refine (gap_signs_bound (Y.G n).kernel ha' (zero_le_one.trans (Y.one n)) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos).trans ?_
  apply le_of_mul_le_mul_left _ hb
  change β * (2 * (Y.X n).law.real (Signs.signed (Y.X n) 0 (Y.time n) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos)) ≤ β * δ
  unfold η at h
  linarith only [h]

end TetrominoDeposition.Mix.GapFamily
