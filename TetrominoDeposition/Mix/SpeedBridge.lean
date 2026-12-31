/- Le Chen. The speed of T:mix-order at a positive fraction is the speed of the library: a function
g with ScoreSpeed α g is X.speed for every diagram X at the fraction α. Book, Chapter 14,
E:power-score. -/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Ages.StickyClock
import TetrominoDeposition.Cell.CellTiltClosure
import TetrominoDeposition.Cell.VelocityClosure
import TetrominoDeposition.Cell.PassageClosure
import TetrominoDeposition.Cell.FlatClosure
import TetrominoDeposition.Cell.Recursion
import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.SpeedBridge

open Graphical Cell

/-- The update in the statement is the real step of the library at a single cell. -/
lemma update_step (e : Bool) (h : Profile ℝ) :
    realStep (cell e) 0 h = realUpdate e (h (-1)) (h 0) (h 1) := by
  obtain ⟨-, hr, hw⟩ := cell_data e
  apply IsGreatest.csSup_eq
  constructor
  · cases e
    · exact ⟨0, by simp [hr], by simp [hw 0 (by simp [hr]), realUpdate]⟩
    · rcases max_choice (h 0 + 1) (max (h (-1)) (h 1)) with q | q
      · exact ⟨0, by simp [hr], by simp [hw 0 (by simp [hr]), realUpdate, q]⟩
      · rcases max_choice (h (-1)) (h 1) with q' | q'
        · refine ⟨-1, by simp [hr], ?_⟩
          simp only [hw (-1) (by simp [hr]), realUpdate, ite_true, q]
          simp [q']
        · refine ⟨1, by simp [hr], ?_⟩
          simp only [hw 1 (by simp [hr]), realUpdate, ite_true, q]
          simp [q']
  · rintro _ ⟨c, hc, rfl⟩
    have hc' : c ∈ readers (cell e) := hc
    dsimp only
    rw [hw c hc']
    rw [hr] at hc'
    cases e
    · obtain rfl : c = 0 := by simpa using hc'
      simp [realUpdate]
    · have : c = -1 ∨ c = 0 ∨ c = 1 := by simpa using hc'
      rcases this with rfl | rfl | rfl <;> simp [realUpdate]

/-- The elementary paths of the statement are the solutions of the graphical construction. -/
lemma line_solution {n : Counts} {b : Bits} (hn : regular n) (z : ℝ) (h : ℤ → Time → ℝ) :
    LinePath n b z h ↔ Solution realStep n (marks b) 0 (fun i => z * i) (fun t i => h i t) := by
  have at_cell (i : ℤ) (t : Time) (e : Bool) :
      realStep (cell e) 0 (fun c => leftLim (h (i+c)) t) =
        realUpdate e (leftLim (h (i-1)) t) (leftLim (h i) t) (leftLim (h (i+1)) t) := by
    rw [update_step]
    simp only [add_zero, sub_eq_add_neg]
  constructor
  · intro hp
    refine ⟨?_, fun i => (hp i).2.1, ?_, ?_⟩
    · intro t ht
      obtain rfl : t = 0 := nonpos_iff_eq_zero.mp ht
      exact funext fun i => (hp i).1
    · intro i s t _ hst hquiet
      exact (hp i).2.2.1 s t hst ((silent_iff hn hst).mp hquiet)
    · rintro t ht i _ ⟨hr, rfl⟩ j hj
      rw [marks, (cell_data _).1, Finset.mem_singleton] at hj
      subst j
      rw [add_zero]
      exact ((hp i).2.2.2 t ht hr.2).trans (at_cell i t _).symm
  · rintro ⟨start, cad, quiet, step⟩ i
    refine ⟨congrFun (start 0 le_rfl) i, cad i, ?_, ?_⟩
    · exact fun s t hst he => quiet i s t bot_le hst ((silent_iff hn hst).mpr he)
    · intro t ht hlt
      have hstep := step t ht i _ ⟨⟨ht,hlt⟩,rfl⟩ 0 (by simp [marks, (cell_data _).1])
      rw [add_zero] at hstep
      exact hstep.trans (at_cell i t _)

/-- Heights from every real line exist on every marked space, at every fraction including zero and
one, and one full event gives uniqueness among all deterministic trajectories. -/
theorem line_heights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (h : MarkedClocks α P N B) (z : ℝ) :
    ∃ H, LineHeights P N B z H ∧ ∀ᵐ ω ∂P, ∀ k, LinePath (N ω) (B ω) z k → k = H ω := by
  obtain ⟨U, hU, use⟩ := passageComposition
  have hg := (depth_and_good (N := N) (P := P) h.1).2
  refine ⟨fun ω i t => U (N ω) (marks (B ω)) 0 (fun i => z * i) t i, ⟨fun i t => ?_, ?_⟩, ?_⟩
  · obtain ⟨read, hr, he⟩ := hU 0 t i
    simp only [he]
    refine hr.comp (Measurable.prodMk ?_ measurable_const)
    exact (measurable_stopped t).comp (h.1.1.prodMk (marks_meas.comp h.2.1))
  · filter_upwards [hg] with ω hω
    exact (line_solution hω.1 z _).mpr (((use _ hω (marks (B ω))).1.1 0 _).1)
  · filter_upwards [hg] with ω hω k hk
    have := ((use _ hω (marks (B ω))).1.1 0 _).2 _ ((line_solution hω.1 z _).mp hk)
    exact funext fun i => funext fun t => congrFun (congrFun this t) i

/-- On one full event every version of the heights is read by the library's line score, at all
times and slopes z of the version. The output site is zero. -/
theorem line_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (h : MarkedClocks α P N B) {z : ℝ}
    {H : Ω → ℤ → Time → ℝ} (hH : LineHeights P N B z H) :
    ∀ᵐ ω ∂P, ∀ t, H ω 0 t = scoreFromZero N (marks ∘ B) .output z 0 t ω := by
  obtain ⟨U, -, use⟩ := cellTilt.{0}.1
  filter_upwards [hH.2, (depth_and_good (N := N) (P := P) h.1).2] with ω hp hω
  intro t
  obtain ⟨ev, tilt⟩ := use _ hω (marks (B ω))
  have e := (ev.1 0 _).2 _ ((line_solution hω.1 z _).mp hp)
  have e0 : H ω 0 t = U (N ω) (marks (B ω)) 0 (fun x => z * (x : ℝ)) t 0 :=
    congrFun (congrFun e t) 0
  have := tilt t 0 z
  rw [Int.cast_zero, mul_zero, sub_zero] at this
  exact e0.trans this

/-- **The two speeds agree at every positive fraction and every slope.** -/
theorem score_speed_eq.{v} {S : Type v} [MeasurableSpace S] (X : Ages.Diagram S) {g : ℝ → ℝ}
    (hg : ScoreSpeed.{v} X.α g) : X.speed = g := by
  funext u
  have hα := X.pos
  have hd : 0 < √(X.α:ℝ) := Real.sqrt_pos.mpr hα
  have hsq : √(X.α:ℝ)*√(X.α:ℝ) = X.α := Real.mul_self_sqrt hα.le
  let e := unitInterval.toNNReal X.α
  have he : (e:ℝ) = X.α := rfl
  have he' : 0 < e := NNReal.coe_pos.mp hα
  obtain ⟨H,hH,-⟩ := line_heights X.clocks (u/√(X.α:ℝ))
  obtain ⟨hi,hl⟩ := hg u S X.law (fun ω s => √(X.α:ℝ)*H ω 0 (s/e) - √(X.α:ℝ)*(1-X.α)*s/X.α)
    (.inl ⟨hα,X.N,X.B,H,X.clocks,hH,fun _ _ => rfl⟩)
  have lim := ((commonVelocity.{v} (cellLaw X.α) (cell_interacts hα) S X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).2.1 .output (u/√(X.α:ℝ)) 0).2
  have ht : Tendsto (fun s : ℝ≥0 => s/e) atTop atTop := tendsto_id.atTop_div_const he'
  have lim' := ((lim.comp ht).div_const √(X.α:ℝ)).sub_const X.drift
  refine tendsto_nhds_unique lim' (hl.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with s hs
  have hs' : 0 < (s:ℝ) := NNReal.coe_pos.mpr hs
  have hm : (∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u/√(X.α:ℝ)) 0 (s/e) ω ∂X.law) =
      ∫ ω, H ω 0 (s/e) ∂X.law := by
    apply integral_congr_ae
    filter_upwards [line_score X.clocks hH] with ω hω using (hω _).symm
  have hint : Integrable (fun ω => √(X.α:ℝ)*H ω 0 (s/e)) X.law := by
    refine ((hi s).add (integrable_const (√(X.α:ℝ)*(1-X.α)*s/X.α))).congr
      (.of_forall fun ω => ?_)
    simp only [Pi.add_apply,sub_add_cancel]
  rw [integral_sub hint (integrable_const _),integral_const_mul,integral_const,probReal_univ,
    one_smul]
  simp only [comp_apply,meanRatio,hm,Ages.Diagram.drift,Ages.Diagram.d,NNReal.coe_div,he]
  generalize (∫ ω, H ω 0 (s/e) ∂X.law) = I
  have h₁ : I/((s:ℝ)/X.α)/√(X.α:ℝ) = √(X.α:ℝ)*I/s := by
    rw [div_div_eq_mul_div,div_div,div_eq_div_iff (by positivity) hs'.ne']
    linear_combination (-I*s)*hsq
  rw [h₁]
  field_simp

/-- The same statement with the fraction named separately. -/
theorem score_speed_at.{v} {S : Type v} [MeasurableSpace S] {α : unitInterval} {g : ℝ → ℝ}
    (hg : ScoreSpeed.{v} α g) (X : Ages.Diagram S) (hX : X.α = α) : X.speed = g := by
  subst hX
  exact score_speed_eq X hg

end TetrominoDeposition.Mix.SpeedBridge
