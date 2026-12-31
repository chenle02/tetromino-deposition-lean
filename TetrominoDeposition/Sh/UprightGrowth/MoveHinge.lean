/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/MoveHinge.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.Shape
public import TetrominoDeposition.Sh.MoveGain

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell
open Cell.Competition (Letter schedule letters raw supplied keepOrdinary runPair readsOn)

universe u

open MoveSearch

section Hinge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- X − Y_n at slope v. Both scores are measured from the initial line. -/
def tiltedDiff (N : Ω → Counts) (t : Time) (v : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  field N t v 0 ω - field N t v n ω

/-- U_n(b) = E(X − Y_n − b)₊. -/
def tiltedHinge (P : Measure Ω) (N : Ω → Counts) (t : Time) (v : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ ω, max (tiltedDiff N t v n ω - b) 0 ∂P

end Hinge

/-- The price of two anchors at every real slope and price. The box
gains are nonnegative and their means tend to U_{n+1}(b) − U_n(b). -/
def BarHinge : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (t : Time) (v : ℝ),
    let U := tiltedHinge P N t v
    (∀ n : ℕ, Integrable (tiltedDiff N t v n) P ∧ (∫ ω, tiltedDiff N t v n ω ∂P) = 0 ∧
      Growth.spread P N t v n = 2 * U n 0) ∧
    (∀ (b : ℝ) (n : ℕ), 1 ≤ n →
      let D := fun q ω => boxGain (3/4) n v b t q (N ω) full
      (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
      Tendsto (fun q => ∫ ω, D q ω ∂P) atTop (𝓝 (U (n+1) b - U n b))) ∧
    (∀ b : ℝ, Monotone fun n => U n b) ∧ Monotone (Growth.spread P N t v)

lemma move_mem : (3/4:ℝ) ∈ Icc (0:ℝ) 1 := ⟨rate_mem.1.le, rate_mem.2⟩

lemma run_score {n : Counts} (hn : good n) (t : Time) (u : ℝ) (i : ℤ) :
    run (3/4) n full 0 (fun x => u * x) t i =
      score (3/4) n full i (initialWindow t) .output u + u * i := by
  have k := incoming (ρ := 3/4) hn full i (initialWindow t) u
  simp only [initialWindow] at k ⊢
  linarith

variable {n : Counts} {w : List Letter} {t : Time} {y : ℤ} {v b : ℝ}

/-- The price of the two outputs 0 and y of the whole line. -/
def linePrice (y : ℤ) (v b : ℝ) (t : Time) (n : Counts) : ℝ :=
  max (score (3/4) n full 0 (initialWindow t) .output v)
    (score (3/4) n full y (initialWindow t) .output v + b)

lemma line_price (hn : good n) (y : ℤ) (v b : ℝ) (t : Time) :
    linePrice y v b t n = max (run (3/4) n full 0 (fun x => v * x) t 0)
      (run (3/4) n full 0 (fun x => v * x) t y - v * y + b) := by
  rw [run_score hn,run_score hn,linePrice]
  simp

lemma price_le (hn : good n) {i j : ℤ} (g : readsOn i j n full t w) (y : ℤ) (v b : ℝ) :
    priced (3/4) y v b w ≤ linePrice y v b t n := by
  obtain ⟨J,hJ,rfl⟩ := g
  have k (z : ℤ) : (letters full J).foldr (readRow (3/4)) (fun x => v * x) z ≤
      run (3/4) n full 0 (fun x => v * x) t z := by
    obtain ⟨Γ,hΓ,he⟩ := ((eventually_ge_atTop (Finset.Ico i j)).and
      (eventually_run (3/4) hn (s := 0) (t := t) bot_le z)).exists
    obtain ⟨K,hK,-⟩ := Competition.schedule_exists hn.1 0 t Γ
    rw [he full _,← schedule_run move_mem hK hn]
    exact subword_row (3/4) (hJ.subword hK hΓ full) _ z
  rw [line_price hn]
  exact max_le_max (k 0) (add_le_add (sub_le_sub_right (k y) _) le_rfl)

lemma eventual_price (hn : good n) (y : ℤ) (v b : ℝ) (t : Time) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ 0 t J →
      priced (3/4) y v b (letters full J) = linePrice y v b t n := by
  filter_upwards [eventually_run (3/4) hn (s := 0) (t := t) bot_le 0,
    eventually_run (3/4) hn (s := 0) (t := t) bot_le y] with Λ e f J hJ
  rw [line_price hn,e full _,f full _]
  simp only [priced,schedule_run move_mem hJ hn]

lemma large_boxes (hn : good n) (y : ℤ) (v b : ℝ) (t : Time) :
    ∀ᶠ q : ℕ in atTop,
      priced (3/4) y v b (raw (-q : ℤ) (2*q+2) n full t) = linePrice y v b t n ∧
      priced (3/4) y v b (keepOrdinary (supplied (-q : ℤ) (2*q+2) n full t)) =
        linePrice y v b t n := by
  obtain ⟨Λ,hΛ⟩ := eventually_atTop.1 (eventual_price hn y v b t)
  filter_upwards [Competition.contains_eventually Λ] with q hq
  obtain ⟨⟨J,hJ,e⟩,⟨K,hK,f⟩⟩ := (pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn.1 full
  rw [← e,← f]
  refine ⟨hΛ _ ?_ J hJ,hΛ _ hq K hK⟩
  intro i hi
  have h := Finset.mem_Ico.mp (hq hi)
  exact Finset.mem_Ico.mpr (by omega)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma line_int (_hA : AnchorLayer.{u}) (hN : Clocks P N) (y : ℤ) (v b : ℝ) (t : Time) :
    Integrable (fun ω => linePrice y v b t (N ω)) P :=
  (field_int hN t v 0).sup ((field_int hN t v y).add (integrable_const b))

lemma price_avg (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (y : ℤ) (v b : ℝ)
    (V : ℕ → Counts → List Letter)
    (hm : ∀ q, AEMeasurable (fun ω => priced (3/4) y v b (V q (N ω))) P)
    (hr : ∀ q n, regular n → ∃ a c, readsOn a c n full t (V q n))
    (he : ∀ n, good n → ∀ᶠ q in atTop, priced (3/4) y v b (V q n) = linePrice y v b t n) :
    (∀ q, Integrable (fun ω => priced (3/4) y v b (V q (N ω))) P) ∧
      Tendsto (fun q => ∫ ω, priced (3/4) y v b (V q (N ω)) ∂P) atTop
        (𝓝 (∫ ω, linePrice y v b t (N ω) ∂P)) := by
  have hi := line_int hA hN y v b t
  have hb q : ∀ᵐ ω ∂P, ‖priced (3/4) y v b (V q (N ω))‖ ≤ linePrice y v b t (N ω) := by
    filter_upwards [search_event hN] with ω hw
    obtain ⟨a,c,g⟩ := hr q _ hw.1.1
    rw [Real.norm_of_nonneg (price_nonneg _ _ _ _ _)]
    exact price_le hw.1 g y v b
  refine ⟨fun q => hi.mono' (hm q).aestronglyMeasurable (hb q),?_⟩
  apply tendsto_integral_of_dominated_convergence _ (fun q => (hm q).aestronglyMeasurable) hi hb
  filter_upwards [search_event hN] with ω hw
  exact tendsto_const_nhds.congr' ((he _ hw.1).mono fun _ e => e.symm)

lemma base_avg (hA : AnchorLayer.{u}) (hN : Clocks P N) (hB : MarkedClocks 1 P N fun _ => full)
    (t : Time) (y : ℤ) (v b : ℝ) :
    let F := fun (q : ℕ) ω =>
      priced (3/4) y v b (keepOrdinary (supplied (-q : ℤ) (2*q+2) (N ω) full t))
    (∀ q, Integrable (F q) P) ∧
      Tendsto (fun q => ∫ ω, F q ω ∂P) atTop (𝓝 (∫ ω, linePrice y v b t (N ω) ∂P)) :=
  price_avg hA hN t y v b (fun q n => keepOrdinary (supplied (-q : ℤ) (2*q+2) n full t))
    (fun q => Competition.baseBox_meas hB t q (priced (3/4) y v b))
    (fun q n hn => ⟨_,_,((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn full).2⟩)
    (fun _ hn => (large_boxes hn y v b t).mono fun _ g => g.2)

lemma shifted_avg (hA : AnchorLayer.{u}) (hN : Clocks P N) (hB : MarkedClocks 1 P N fun _ => full)
    (t : Time) (y : ℤ) (v b : ℝ) :
    let F := fun (q : ℕ) ω => priced (3/4) (y+1) v b
      (moved (3/4) (-q : ℤ) (2*q+2) (runPair y v b) (supplied (-q : ℤ) (2*q+2) (N ω) full t))
    (∀ q, Integrable (F q) P) ∧
      Tendsto (fun q => ∫ ω, F q ω ∂P) atTop (𝓝 (∫ ω, linePrice (y+1) v b t (N ω) ∂P)) := by
  have hl (q : ℕ) := movePairedWords (3/4) (-q : ℤ) (2*q+2) t 1 Ω P N (fun _ => full) hB
    (runPair y v b) (priced (3/4) (y+1) v b)
  have hs := price_avg hA hN t (y+1) v b (fun q n => raw (-q : ℤ) (2*q+2) n full t)
    (fun q => (hl q).aemeasurable_snd)
    (fun q n hn => ⟨_,_,((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn full).1⟩)
    (fun _ hn => (large_boxes hn (y+1) v b t).mono fun _ g => g.1)
  exact ⟨fun q => (hl q).integrable_iff.mpr (hs.1 q),
    hs.2.congr' (Eventually.of_forall fun q => (hl q).integral_eq.symm)⟩

/-! ### The hinge -/

lemma site_mean (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (y : ℤ) :
    ∫ ω, field N t v y ω ∂P = ∫ ω, field N t v 0 ω ∂P := by
  have m : Measurable fun X : AnchorField => (X 0 (initialWindow t)).2 .output v := by fun_prop
  have k := (((hA.2.2.2.2.1 (3/4) rate_mem Ω P N hN).1 y).comp m).integral_eq
  have e : (0:ℤ) + y = y := zero_add y
  change ∫ ω, field N t v (0+y) ω ∂P = ∫ ω, field N t v 0 ω ∂P at k
  rwa [e] at k

lemma tilted_mean (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (n : ℕ) :
    Integrable (tiltedDiff N t v n) P ∧ (∫ ω, tiltedDiff N t v n ω ∂P) = 0 := by
  refine ⟨(field_int hN t v 0).sub (field_int hN t v n),?_⟩
  unfold tiltedDiff
  rw [integral_sub (field_int hN t v 0) (field_int hN t v n),
    site_mean hA hN t v n,sub_self]

lemma spread_hinge (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (n : ℕ) :
    Growth.spread P N t v n = 2 * tiltedHinge P N t v n 0 := by
  obtain ⟨hi,he⟩ := tilted_mean hA hN t v n
  change ∫ ω, |tiltedDiff N t v n ω| ∂P = _
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hi,he,sub_zero]
  simp only [tiltedHinge,sub_zero,PosPart.posPart]

lemma line_mean (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (n : ℕ) (b : ℝ) :
    ∫ ω, linePrice n v b t (N ω) ∂P =
      (∫ ω, field N t v 0 ω ∂P) + b + tiltedHinge P N t v n b := by
  have he (ω : Ω) : linePrice n v b t (N ω) =
      field N t v n ω + b + max (tiltedDiff N t v n ω - b) 0 :=
    Competition.max_price _ _ _
  have hi : Integrable (fun ω => field N t v n ω + b) P :=
    (field_int hN t v n).add (integrable_const b)
  have hj : Integrable (fun ω => max (tiltedDiff N t v n ω - b) 0) P :=
    ((tilted_mean hA hN t v n).1.sub (integrable_const b)).pos_part
  simp_rw [he]
  rw [integral_add hi hj,integral_add (field_int hN t v n) (integrable_const b),
    site_mean hA hN,integral_const,probReal_univ,one_smul]
  rfl

lemma hinge_first (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v b : ℝ) :
    tiltedHinge P N t v 0 b ≤ tiltedHinge P N t v 1 b := by
  obtain ⟨hi,he⟩ := tilted_mean hA hN t v 1
  have hj : Integrable (fun ω => max (tiltedDiff N t v 1 ω - b) 0) P :=
    (hi.sub (integrable_const b)).pos_part
  have z : tiltedHinge P N t v 0 b = max (-b) 0 := by simp [tiltedHinge, tiltedDiff]
  rw [z]
  refine max_le ?_ (integral_nonneg fun ω => le_max_right _ _)
  have k := integral_mono (hi.sub (integrable_const b)) hj fun ω => le_max_left _ _
  simp only [Pi.sub_apply] at k
  rw [integral_sub hi (integrable_const b),he,integral_const,probReal_univ,one_smul,zero_sub] at k
  exact k

lemma box_avg (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v b : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    let D := fun q ω => boxGain (3/4) n v b t q (N ω) full
    (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
      Tendsto (fun q => ∫ ω, D q ω ∂P) atTop
        (𝓝 (tiltedHinge P N t v (n+1) b - tiltedHinge P N t v n b)) := by
  have hB : MarkedClocks 1 P N fun _ => full := Cell.all_true (inputs hN)
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨hi,hf⟩ := shifted_avg hA hN hB t n v b
  obtain ⟨hj,hg⟩ := base_avg hA hN hB t n v b
  refine ⟨fun q => ⟨(hi q).sub (hj q),fun _ => gain_nonneg (3/4) hy _ _ _ _ _⟩,?_⟩
  have he := hf.sub hg
  have c : ((n:ℤ)+1) = ((n+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [c,line_mean hA hN,line_mean hA hN,add_sub_add_left_eq_sub] at he
  exact he.congr' (Eventually.of_forall fun q => (integral_sub (hi q) (hj q)).symm)

lemma hinge_mono (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v b : ℝ) :
    Monotone fun n => tiltedHinge P N t v n b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hinge_first hA hN t v b
  · obtain ⟨hi,he⟩ := box_avg hA hN t v b hn
    exact sub_nonneg.mp (ge_of_tendsto he (Eventually.of_forall fun q =>
      integral_nonneg (hi q).2))

open MoveSearch

theorem barHinge (hA : AnchorLayer.{u}) : BarHinge.{u} := by
  intro Ω _ P _ N hN t v
  refine ⟨fun n => ⟨(tilted_mean hA hN t v n).1,(tilted_mean hA hN t v n).2,
    spread_hinge hA hN t v n⟩,fun b n hn => box_avg hA hN t v b hn,hinge_mono hA hN t v,?_⟩
  intro m n h
  rw [spread_hinge hA hN,spread_hinge hA hN]
  exact mul_le_mul_of_nonneg_left (hinge_mono hA hN t v 0 h) zero_le_two

end TetrominoDeposition.Sh.Upright.Growth
