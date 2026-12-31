/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorSides
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Mix.Frac.ScoreLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v g : ℝ} {w : Window} {z : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {N' : Ω' → Counts}

/-! ### Bounds of the mean -/

lemma mean_upper (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : fieldMean ρ P N side z t u ≤ 3*Real.exp 1*(1+|u|)*t := by
  obtain ⟨-,-,hi,hm,-⟩ := depth_bound h side (initialWindow t) z
  have e : span (initialWindow t) = t := tsub_zero t
  rw [e] at hm
  have := integral_mono_ae (score_int hρ h z (initialWindow t) side u) (hi.const_mul (1+|u|))
    ((search_event h).mono fun ω e => (score_range (unit_mem hρ) e.1 e.2).2)
  refine this.trans ?_
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+|u| by positivity)
  linarith

/-- A path to a site at distance i has at least |i| rings, each of value at least ρ. -/
lemma fan_far (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) {i : ℤ} (hi : 0 ≤ fan ρ n w z side i) :
    ρ*|(i:ℝ)| ≤ fan ρ n w z side i := by
  obtain ⟨⟨cs,⟨q,h⟩,e⟩,-⟩ := (best_coe hn w.property).mp ((pair_coe hρ).mpr ⟨hi,rfl⟩)
  have hd := (((route_bounds _ _ _ _ _ _ _ _ h).2.2 side).2 full rfl).2.1
  have hd' : |i| ≤ (cs.length : ℤ) := by
    cases side with
    | output => simpa [EndFixed.start,EndFixed.finish] using hd
    | input => simpa [EndFixed.start,EndFixed.finish,abs_neg] using hd
  have hr : |(i:ℝ)| ≤ cs.length := by exact_mod_cast hd'
  rw [e]
  exact (mul_le_mul_of_nonneg_left hr hρ.1).trans (reward_bounds hρ cs).1

/-- The extreme site on the side of the tilt. -/
lemma score_reach (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    (ρ+|u|) * (if 0 ≤ slope side u then (reachRight ρ side n w z : ℝ)
      else reachLeft ρ side n w z) ≤ score ρ n full z w side u := by
  split
  · next h0 =>
    have hf := (reach_right_iff (side:=side) (w:=w) (z:=z) hρ hn he _).mp le_rfl
    have h₁ := fan_far hρ hn hf
    have h₂ := ((score_attained (u:=u) hρ hn he).2 _ hf).1
    rw [Int.cast_natCast,Nat.abs_cast] at h₁
    rw [Int.cast_natCast] at h₂
    rw [← slope_abs side u,abs_of_nonneg h0,add_mul]
    linarith
  · next h0 =>
    have hf := (reach_left_iff (side:=side) (w:=w) (z:=z) hρ hn he _).mp le_rfl
    have h₁ := fan_far hρ hn hf
    have h₂ := ((score_attained (u:=u) hρ hn he).2 _ hf).1
    rw [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast] at h₁
    rw [Int.cast_neg,Int.cast_natCast] at h₂
    rw [← slope_abs side u,abs_of_neg (not_le.mp h0),add_mul]
    linarith

lemma mean_reach (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (t : Time)
    (u : ℝ) : (ρ+|u|)*t ≤ fieldMean ρ P N side z t u := by
  obtain ⟨⟨h₁,e₁⟩,h₂,e₂⟩ := reach_mean hρ h side z t
  have hi := score_int hρ h z (initialWindow t) side u
  have hp := (search_event h).mono fun ω e =>
    score_reach (z:=z) (w:=initialWindow t) (side:=side) (u:=u) (unit_mem hρ) e.1 e.2
  by_cases h0 : 0 ≤ slope side u
  · simp only [h0,ite_true] at hp
    refine le_of_eq_of_le ?_ (integral_mono_ae (h₁.const_mul _) hi hp)
    rw [integral_const_mul,e₁]
  · simp only [h0,ite_false] at hp
    refine le_of_eq_of_le ?_ (integral_mono_ae (h₂.const_mul _) hi hp)
    rw [integral_const_mul,e₂]

/-- Without the reward the score is at most the score with reward ρ. -/
lemma score_zero (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    lineScore n (marks full) z w side u ≤ score ρ n full z w side u := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [← (cellRecovery.2.2 n hn full).2 z w side u]
  obtain ⟨i,hi,e⟩ := (score_attained (z:=z) (w:=w) (side:=side) (u:=u) h0 hn he).1
  obtain ⟨⟨cs,⟨q,h⟩,e'⟩,-⟩ := (best_coe hn w.property).mp ((pair_coe h0).mpr ⟨hi,rfl⟩)
  have hv : fan 0 n w z side i ≤ reward ρ cs := by
    rw [e']
    have : (cs.count 0 : ℝ) ≤ cs.length := by exact_mod_cast List.count_le_length
    have := mul_nonneg hρ.1 (sub_nonneg.mpr this)
    simp only [reward]
    linarith
  have hb := le_best (ρ:=ρ) hn w.property ⟨cs,⟨q,h⟩,rfl⟩
  have hp : best ρ n full w.val.1 w.val.2 (side.start z i) (side.finish z i) ≠ ⊥ :=
    ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hb)
  have hf : 0 ≤ fan ρ n w z side i := (pair_path hρ).mp hp
  rw [(pair_coe hρ).mpr ⟨hf,rfl⟩,WithBot.coe_le_coe] at hb
  have := ((score_attained (z:=z) (w:=w) (side:=side) (u:=u) hρ hn he).2 i hf).1
  rw [e]
  have hb' : reward ρ cs ≤ fan ρ n w z side i := hb
  linarith

lemma one_le_speed.{v} {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (u : ℝ)
    (hg : ∀ t : Time, 0 < t → fieldMean ρ P N .output 0 t u / t ≤ g) : 1 ≤ g := by
  have hi := plain_inputs h (cell true)
  have hμ : 0 < Measure.dirac (cell true) {m | interacting m} := by
    rw [Measure.dirac_apply_of_mem (show interacting (cell true) from Or.inl rfl)]
    exact one_pos
  obtain ⟨-,hv,-,-,hb⟩ := commonVelocity (Measure.dirac (cell true)) hμ S P N _ hi
  refine (hb u).1.trans ((hv .output u 0).1.2 ?_)
  rintro _ ⟨t,ht,rfl⟩
  refine le_trans ?_ (hg t ht)
  refine div_le_div_of_nonneg_right ?_ (NNReal.coe_nonneg t)
  refine integral_mono_of_nonneg ?_ (score_int hρ h 0 (initialWindow t) .output u) ?_
  · filter_upwards [search_event h] with ω e
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have := (score_range (z:=0) (w:=initialWindow t) (side:=.output) (u:=u) h0 e.1 e.2).1
    rwa [(cellRecovery.2.2 _ e.1 full).2 0 _ _ u] at this
  · exact (search_event h).mono fun ω e => score_zero (unit_mem hρ) e.1 e.2

/-! ### One speed -/

/-- The mean depends on the law of the clocks only. -/
lemma mean_law (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (h' : Clocks Q N') (side : EndFixed)
    (z : ℤ) (t : Time) (u : ℝ) : fieldMean ρ P N side z t u = fieldMean ρ Q N' side z t u := by
  let F := fun n => (readField ρ n z (initialWindow t)).2 side u
  have mF : Measurable F := score_meas ρ side z u (initialWindow t)
  have e : IdentDistrib N N' P Q := ⟨h.1.aemeasurable,h'.1.aemeasurable,Mix.Frac.clock_law h h'⟩
  have e₁ : fieldMean ρ P N side z t u = ∫ ω, F (N ω) ∂P :=
    integral_congr_ae ((field_ae (unit_mem hρ) h).mono fun ω e =>
      (congrArg (fun X : AnchorField => (X z (initialWindow t)).2 side u) e).symm)
  have e₂ : fieldMean ρ Q N' side z t u = ∫ ω, F (N' ω) ∂Q :=
    integral_congr_ae ((field_ae (unit_mem hρ) h').mono fun ω e =>
      (congrArg (fun X : AnchorField => (X z (initialWindow t)).2 side u) e).symm)
  rw [e₁,e₂]
  exact (e.comp mF).integral_eq

def speedOf (ρ : ℝ) (P : Measure Ω) (N : Ω → Counts) (side : EndFixed) (u : ℝ) : ℝ :=
  sSup ((fun t : Time => fieldMean ρ P N side 0 t u/t) '' Ioi 0)

lemma speed_lub (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) :
    IsLUB ((fun t : Time => fieldMean ρ P N side 0 t u/t) '' Ioi 0) (speedOf ρ P N side u) ∧
      Tendsto (fun t : Time => fieldMean ρ P N side 0 t u/t) atTop (𝓝 (speedOf ρ P N side u)) :=
  rate_limit (fun t => mean_nonneg hρ h side 0 t u) (fun a b => mean_add hρ h side 0 a b u)
    fun t => mean_upper hρ h side 0 t u

lemma speed_sides (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ) :
    speedOf ρ P N side u = speedOf ρ P N .output u := by
  cases side with
  | output => rfl
  | input =>
    exact le_antisymm
      (speed_le hρ h .input u (speed_lub hρ h .input u).1 (speed_lub hρ h .output u).1)
      (speed_le hρ h .output u (speed_lub hρ h .output u).1 (speed_lub hρ h .input u).1)

lemma speed_at (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (h' : Clocks Q N') (side : EndFixed)
    (z : ℤ) (u : ℝ) :
    IsLUB ((fun t : Time => fieldMean ρ Q N' side z t u/t) '' Ioi 0) (speedOf ρ P N .output u) ∧
      Tendsto (fun t : Time => fieldMean ρ Q N' side z t u/t) atTop
        (𝓝 (speedOf ρ P N .output u)) := by
  have e : (fun t : Time => fieldMean ρ Q N' side z t u/t) =
      fun t : Time => fieldMean ρ P N side 0 t u/t :=
    funext fun t => by rw [mean_site hρ h' side z,mean_law hρ h' h]
  rw [e,← speed_sides hρ h side u]
  exact speed_lub hρ h side u

theorem anchorLimit.{v} : AnchorLimit.{v} := by
  intro ρ hρ
  have hρ' := unit_mem hρ
  by_cases hex : ∃ (S : Type v) (_ : MeasurableSpace S) (P : Measure S) (N : S → Counts),
      IsProbabilityMeasure P ∧ Clocks P N
  · obtain ⟨S,_,P,N,_,h⟩ := hex
    let m := fieldMean ρ P N .output 0
    have hl (u : ℝ) := (speed_lub hρ h .output u).1
    have below (u : ℝ) (t : Time) (ht : 0 < t) : m t u ≤ speedOf ρ P N .output u * t :=
      (div_le_iff₀ (show (0:ℝ) < t from ht)).mp ((hl u).1 (mem_image_of_mem _ ht))
    have above {u b : ℝ} (hb : ∀ t : Time, 0 < t → m t u ≤ b*t) : speedOf ρ P N .output u ≤ b :=
      (hl u).2 (by
        rintro _ ⟨t,ht,rfl⟩
        exact (div_le_iff₀ (show (0:ℝ) < t from ht)).mpr (hb t ht))
    have means := (anchorMeans ρ hρ S P N h .output 0).2
    have lip (u v : ℝ) : speedOf ρ P N .output u - speedOf ρ P N .output v ≤ |u-v| := by
      rw [sub_le_iff_le_add]
      refine above fun t ht => ?_
      have h₁ := (le_abs_self _).trans ((means t).2.2 u v)
      have h₂ := below v t ht
      change m t u - m t v ≤ _ at h₁
      linarith
    refine ⟨speedOf ρ P N .output,fun S' _ Q _ N' h' side z u => speed_at hρ h h' side z u,
      ⟨convex_univ,fun u _ v _ a b ha hb hab => above fun t ht => ?_⟩,fun u => ?_,
      fun u v => abs_sub_le_iff.mpr ⟨lip u v,abs_sub_comm u v ▸ lip v u⟩,
      fun u => ⟨max_le ?_ ?_,?_⟩⟩
    · have h₁ := (means t).1.2 (mem_univ u) (mem_univ v) ha hb hab
      have h₂ := mul_le_mul_of_nonneg_left (below u t ht) ha
      have h₃ := mul_le_mul_of_nonneg_left (below v t ht) hb
      simp only [smul_eq_mul] at h₁ ⊢
      change m t (a*u+b*v) ≤ a * m t u + b * m t v at h₁
      linarith
    · have e : (fun t : Time => fieldMean ρ P N .output 0 t (-u)/t) =
          fun t : Time => fieldMean ρ P N .output 0 t u/t :=
        funext fun t => by rw [mean_even hρ h]
      rw [speedOf,e]
      rfl
    · exact one_le_speed hρ h u fun t ht => (hl u).1 (mem_image_of_mem _ ht)
    · have h₁ := mean_reach hρ h .output 0 1 u
      have h₂ := below u 1 one_pos
      simpa using h₁.trans h₂
    · exact above fun t _ => mean_upper hρ h .output 0 t u
  · refine ⟨fun u => max 1 (ρ+|u|),fun S _ P _ N h => (hex ⟨S,_,P,N,‹_›,h⟩).elim,?_,
      fun u => by simp only [abs_neg],fun u v => ?_,fun u => ⟨le_rfl,?_⟩⟩
    · exact (convexOn_const 1 convex_univ).sup
        ((convexOn_const ρ convex_univ).add ⟨convex_univ,fun x _ y _ a b ha hb _ => by
          simp only [smul_eq_mul]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]⟩)
    · refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),add_sub_add_left_eq_sub]
      exact abs_abs_sub_abs_le_abs_sub u v
    · have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have := abs_nonneg u
      refine max_le ?_ ?_ <;> nlinarith [hρ.2,mul_nonneg (sub_nonneg.mpr he) this]

end TetrominoDeposition.Sh.Anchor
