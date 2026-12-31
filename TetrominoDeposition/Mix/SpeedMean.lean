/-
Le Chen. `UniformMeanTail` from the tail around medians (part B) and the exponential moments
of unit F1. Book, L:power-centre and E:power-mean-tail. The passage from a centre to the mean
is the library's (Cell/MeanTail*).
-/
module

public import TetrominoDeposition.Mix.SpeedTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Cell.MeanTailClosure
public import TetrominoDeposition.Ages.SpeedInputSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

/-- What part B has to give: the tail around every median, at scales of the usual size.
This is `Cell.StripIteration` in sticky units, with the constants before the fraction. -/
def MedianTail : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        let h := powers H K ζ
        let q := momentOrder H
        K ∈ Usable X h a q → ∀ u : ℝ, |u| < a →
          heightScale h X.speed a u T 1 ≤ T ^ ((1:ℝ)/2 + h.δ) →
            ∀ m : ℝ, isMedian X.law (X.score 0 T u 0) m → ∀ x : ℝ, 0 < x →
              x * (X.law.real {ω | x < |X.score 0 T u 0 ω - m|}) ^ (1/q) /
                envelope h X.speed a u T x ≤ (base H)⁻¹

/-- Chernoff's bound in the two-regime form used by the library. -/
lemma two_regime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} {m D t r : ℝ} (hD : 1 ≤ D) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ θ : ℝ, |θ| ≤ 1/(2*D) → Integrable (fun ω => Real.exp (θ*(F ω-m))) P ∧
      (∫ ω, Real.exp (θ*(F ω-m)) ∂P) ≤ Real.exp ((1+D^2)*θ^2*t)) :
    P.real {ω | r ≤ |F ω-m|} ≤
      2 * Real.exp (-(min (r^2/(1+t)) r)/(4*(1+D^2)^2)) := by
  let K := 1+D^2
  have hK : 1 ≤ K := by unfold K; nlinarith
  have hKD : D ≤ K := by unfold K; nlinarith
  have hK0 : 0 < K := by linarith
  have ht1 : 0 < 1+t := by linarith
  let μ := min (r/(1+t)) 1
  have hμ0 : 0 ≤ μ := le_min (by positivity) zero_le_one
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hμr : μ*(1+t) ≤ r := (le_div_iff₀ ht1).mp (min_le_left _ _)
  have he : min (r^2/(1+t)) r = μ*r := by
    unfold μ
    rw [min_mul_of_nonneg _ _ hr, one_mul]
    congr 1
    ring
  let θ := μ/(2*K)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ : θ ≤ 1/(2*D) := by
    unfold θ
    exact div_le_div₀ zero_le_one hμ1 (by linarith) (by linarith)
  have hb : -θ*r + K*θ^2*t ≤ -(μ*r)/(4*K^2) := by
    have h1 : K*θ^2*t ≤ μ*r/(4*K) := by
      have : K*θ^2*t = μ*(μ*t)/(4*K) := by unfold θ; field_simp; ring
      rw [this]
      gcongr
      linarith
    have h2 : μ*r/(4*K^2) ≤ μ*r/(4*K) := by
      gcongr
      nlinarith
    have h3 : θ*r = 2*(μ*r/(4*K)) := by unfold θ; field_simp; ring
    rw [neg_div]
    linarith
  have side (e : ℝ) (hs : |e| = 1) :
      P.real {ω | r ≤ e*(F ω-m)} ≤ Real.exp (-(μ*r)/(4*K^2)) := by
    have hi := h (θ*e) (by rw [abs_mul,hs,mul_one,abs_of_nonneg hθ0]; exact hθ)
    have hx : ∀ ω, Real.exp (θ*e*(F ω-m)) = Real.exp (θ*(e*(F ω-m))) :=
      fun ω => by rw [mul_assoc]
    simp only [hx] at hi
    have hc := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => e*(F ω-m)) r hθ0 hi.1
    refine hc.trans ((mul_le_mul_of_nonneg_left hi.2 (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) hb)
    have : e^2 = 1 := by rw [← sq_abs,hs,one_pow]
    rw [mul_pow,this,mul_one]
  rw [he]
  have hsub : {ω | r ≤ |F ω-m|} ⊆ {ω | r ≤ 1*(F ω-m)} ∪ {ω | r ≤ (-1)*(F ω-m)} := by
    intro ω hω
    rcases le_abs.mp (show r ≤ |F ω-m| from hω) with h'|h'
    · exact Or.inl (by simpa using h')
    · exact Or.inr (by simpa using h')
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [side 1 (by simp),side (-1) (by simp)]

/-- An integrable fourth power gives the fourth norm. -/
lemma fourth_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {B : ℝ}
    (hF : AEStronglyMeasurable F P) (hB : 0 ≤ B) (hi : Integrable (fun ω => F ω^4) P)
    (hb : (∫ ω, F ω^4 ∂P) ≤ B^4) : MemLp F 4 P ∧ (eLpNorm F 4 P).toReal ≤ B := by
  have e : (fun ω => ‖F ω‖^((4:ENNReal).toReal)) = fun ω => F ω^4 := by
    funext ω
    rw [show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have hm : MemLp F 4 P := (integrable_norm_rpow_iff hF (by norm_num) (by norm_num)).mp
    (by rw [e]; exact hi)
  refine ⟨hm,?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),e,
    ENNReal.toReal_ofReal (by positivity)]
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) hb
    (by positivity)).trans_eq ?_
  rw [show (4:ENNReal).toReal⁻¹ = (((4:ℕ):ℝ))⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hB (by decide)

theorem mean_of_median (hmed : MedianTail.{v}) : UniformMeanTail.{v} := by
  intro b hb
  obtain ⟨H₁,hmed⟩ := hmed b hb
  obtain ⟨_,_,hF⟩ := uniformScore.{v} b (zero_le_one.trans hb)
  have hD : 1 ≤ stickyGain b := gain_pos (zero_le_one.trans hb)
  let D := 1+stickyGain b^2
  have hD' : 1 ≤ D := by unfold D; nlinarith
  refine ⟨10,by norm_num,max H₁ 2040000,fun H hH => ?_⟩
  obtain ⟨T₁,hT₁,hmed⟩ := hmed H ((le_max_left _ _).trans hH)
  have hh : 2040000 ≤ (H:ℝ) := by exact_mod_cast (le_max_right _ _).trans hH
  have hp : 0 < (H:ℝ) := by linarith
  have hd : 0 < 1/(H:ℝ)^4 := by positivity
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hd).eventually_ge_atTop
    (8*D^2*(momentOrder H+1)*(base H)^2))
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT K ζ hz hz' h q hK u hu F
  have ht₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hcut := hT₂ T ((le_max_right _ _).trans hT)
  have ht : 1 ≤ T := hT₁.trans ht₁
  have ho := range_order hh hK.1 hz hz'
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  let A := base H
  let G := X.score 0 T u 0
  let Z := heightScale h X.speed a u T 1
  have hi : Integrable G X.law := SpeedInputProof.score_int X 0 T u 0
  have hB := envelope_controlled ho.valid hv he hu ht
  obtain ⟨_,hs,hr,_⟩ := scaleRatios h ho.valid X.speed hv he a u
    ((abs_nonneg _).trans_lt hu) hu T 1 ht le_rfl
  rw [one_mul] at hr
  have hs' : 0 < Z := zero_lt_one.trans_le hs
  have hε : h.ε ≤ 1/2 := by linarith only [ho.valid.room,ho.valid.hδ]
  have hq : 16 ≤ q := ho.moment
  suffices hh : ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      x*(X.law.real {ω | x < |G ω-c|})^(1/q)/envelope h X.speed a u T x ≤ A⁻¹ by
    obtain ⟨c,hc⟩ := hh
    obtain ⟨h1,h2,h3⟩ := MeanTail.at_mean hB ho.valid.hε.le hε hs' hr.symm ho.big hq hi hc
    have hA := zero_lt_one.trans_le ho.big
    obtain ⟨h4,h5⟩ := fourth_norm (hi.sub (integrable_const (X.mean T u))).aestronglyMeasurable
      (show 0 ≤ 10*A⁻¹*Z by positivity) h1 h2
    exact ⟨h4,h5,h3⟩
  by_cases hsize : Z ≤ T^((1:ℝ)/2+h.δ)
  · obtain ⟨c,hc⟩ := MeanTail.choose (h:=h) (d:=T*X.speed u) (q:=q)
      ho.valid hv he hu ht (by linarith) hi (hK.2 T ht u hu 0)
    exact ⟨c,hmed S X a ha T ht₁ K ζ hz hz' hK u hu hsize c hc⟩
  · have hq' : 0 < q := by linarith
    have hub : |u| ≤ b := hu.le.trans ha.2.1
    have hconc (r : ℝ) (hr : 0 ≤ r) := two_regime (F := G) (m := X.mean T u) hD
      (by linarith : 0 ≤ T) hr
      (fun θ hθ => ((hF S X).2.1 u hub).2.1 T θ (by linarith) hθ 0)
    refine ⟨X.mean T u,fun _ hx => MeanTail.large hB hε hs' hr.symm ho.big hq' ?_ hx⟩
    exact fun _ hy => MeanTail.from_concentration hD' ho.big hq'
      ht hcut (le_of_not_ge hsize) hconc hy

end TetrominoDeposition.Mix
