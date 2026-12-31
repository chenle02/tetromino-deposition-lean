/-
Le Chen. L:mix-n-55, Step 2: a return made of many cheap pieces is unlikely, if each pair of
bins is joined at a small greatest cost with a small probability. The bound p₀ for the pairs
is common to all fractions. The charge for the motion comes from E:mix-41. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RegainPanels
public import TetrominoDeposition.Mix.LossConfined
public import TetrominoDeposition.Shells.GainReturn
public import TetrominoDeposition.Shells.Tilted.TiltBins
public import TetrominoDeposition.Shells.GainClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Regain

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.PassageAgreement Shells.GainBins
open Shells.Common (idx idx_mem site_bounds)
open Shells.Diameter (panel Region ClockLaw)
open Shells.Free (bin)
open Repeated

universe v

/-- Scales with one value. The old statements use the value for the bins or for the costs. -/
def flat (B : ℝ) : Variables.Scales := ⟨fun _ => B, 0, 0, 0, 0⟩

lemma flat_W (B s : ℝ) : (flat B).W s = B ^ 2 := rfl

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The law of the film. -/
def filmMeasure : Measure Cell.AxisZ := (X.law.prod X.law).map (copies X)

instance : IsProbabilityMeasure (filmMeasure X) :=
  (Measure.isProbabilityMeasure_map_iff (copies_meas X).aemeasurable).mpr inferInstance

lemma film_clock : ClockLaw (filmMeasure X) :=
  clockLawSupply axisShift X.α S X.law X.N X.B X.clocks

variable {X}

/-- The excess of a panel over the level h is an event of the variable of E:mix-41. -/
lemma over_motion {ω : S} {u : Cell.RecordZ} {e t A c h : ℝ} {z : ℝ} (hn : regular (X.N ω))
    (hq : ∀ i, ¬ ring (X.N ω) i (X.physical e)) (he : 0 ≤ e) (ht : 0 ≤ t) (hA : 0 < A) (hc : 0 < c)
    (hm : ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q → |(y:ℝ) - z| ≤ A ^ 2 →
      ∀ l ∈ Icc 0 t, ∀ p : ℤ, siteOn X e t ω cs x y q l false p →
        pathValue X t A q + c * (|(p:ℝ) - y| / A ^ 2) ≤ h) :
    ¬ Tilted.Over (launchSpeed X) 0 (c / (X.d * A)) (A / X.d) (A ^ 2)
      (-(X.physical (e + t) : ℝ)) (t / X.α) z h (axis (X.N ω) (X.B ω) u) := by
  rintro ⟨p, hp, hz, hlt⟩
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hr := panel_route hn he ht hp
  have hx : |(p.start:ℝ) - z| ≤ A ^ 2 := by
    rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  have hseg : Ring.Confined.traceLine (X.N ω) (X.B ω) (X.physical e)
      (Ioc (X.physical e) (X.physical (e + t))) p.start p.finish p.reward
      (Ring.Lift.seen p.start (Ring.Lift.visits p.start p.word)) := ⟨p.word, hr, rfl⟩
  have key := cheap_confined X hn hq he ht hA hc (h := h) (K := pathCost X t p.reward)
    (fun cs y' q' hcs l hl p' hs => hm cs y' p.start q' hcs hx l hl p' hs)
    ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
    ((Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).2 hseg) le_rfl (Ring.Box.trace_terminal hseg)
  rw [← panel_cost hp, div_mul_eq_mul_div, le_div_iff₀ hc] at key
  have hA2 : 0 < A ^ 2 := by positivity
  rw [lt_div_iff₀ (by positivity), zero_mul, zero_add, History.displacement, Int.cast_sub] at hlt
  have e₁ : c / (X.d * A) * |(p.finish:ℝ) - p.start| =
      |(p.finish:ℝ) - p.start| * c / A ^ 2 * (A / X.d) := by field_simp
  have e₂ : |(p.finish:ℝ) - p.start| * c / A ^ 2 ≤
      h + X.d * p.cost (launchSpeed X) / A := by
    rw [div_le_iff₀ hA2]; exact key
  have e₃ : (h + X.d * p.cost (launchSpeed X) / A) * (A / X.d) =
      h * (A / X.d) + p.cost (launchSpeed X) := by field_simp
  have := mul_le_mul_of_nonneg_right e₂ (show 0 ≤ A / X.d by positivity)
  rw [e₃, ← e₁] at this
  linarith

end OneDiagram

/-- The variable of one interval and one bin, on the film. -/
theorem bin_var (hmot : UniformMotion.{v}) : ∃ c τ C t₀ : ℝ, 0 < c ∧ 0 < τ ∧ 0 < C ∧ 1 ≤ t₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₀ ≤ t → IsScale X t A →
      ∀ e z : ℝ, 0 ≤ e → ∃ Z : Cell.AxisZ → ℝ, Measurable Z ∧
        (Region.mk (-(X.physical (e + t) : ℝ)) (-(X.physical (e + t) : ℝ) + t / X.α) univ).Local Z ∧
        Integrable (fun Y => Real.exp (τ * Z Y)) (filmMeasure X) ∧
        (∫ Y, Real.exp (τ * Z Y) ∂filmMeasure X) ≤ C ∧
        ∀ᵐ w ∂X.law.prod X.law, ∀ p : History,
          panel (-(X.physical (e + t) : ℝ)) (t / X.α) (copies X w) p →
          (p.start:ℝ) ∈ Ico z (z + A ^ 2) →
            c * |(p.displacement:ℝ)| / A ^ 2 - X.d * p.cost (launchSpeed X) / A ≤
              Z (copies X w) := by
  obtain ⟨_, c, F, σ, t₀, -, -, hc, hF, hσ, ht₀, hmot⟩ := hmot
  let τ := σ / 2
  have hτ : 0 < τ := half_pos hσ
  refine ⟨c, τ, Real.exp (τ * 0) + Real.exp (τ * (0 + 1)) * (1 + F * (1 - Real.exp (-τ))⁻¹), t₀, hc,
    hτ, ?_, ht₀, ?_⟩
  · have : 0 < 1 - Real.exp (-τ) := by
      have := Real.exp_lt_one_iff.mpr (show -τ < 0 by linarith)
      linarith
    positivity
  intro S _ X t A ht hA e z he
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have ht0 : 0 ≤ t := zero_le_one.trans (ht₀.trans ht)
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨G, -, -, htail, hG⟩ := hmot S X t A ht hA e z he
  let a : ℝ := -(X.physical (e + t) : ℝ)
  let Ov := fun u => Tilted.Over (launchSpeed X) 0 (c / (X.d * A)) (A / X.d) (A ^ 2) a (t / X.α) z u
  obtain ⟨E, hE⟩ := Tilted.over_reader (launchSpeed X) 0 (c / (X.d * A)) (A / X.d) (A ^ 2) a
    (t / X.α) z 0
  choose T hT using fun n : ℕ => Tilted.over_reader (launchSpeed X) 0 (c / (X.d * A)) (A / X.d)
    (A ^ 2) a (t / X.α) z (0 + (n + 1))
  have hTb : ∀ n : ℕ, (filmMeasure X).real (T n) ≤ F * Real.exp (-(2 * τ * (n + 1))) := by
    intro n
    have h₁ := htail (n + 1) (by positivity)
    rw [show σ * ((n:ℝ) + 1) = 2 * τ * (n + 1) by simp only [τ]; ring] at h₁
    refine le_trans ?_ h₁
    rw [← copy_real X {ω | (n:ℝ) + 1 < G (slabRecord X e t ω)}, filmMeasure,
      map_measureReal_apply (copies_meas X) (hT n).1]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have h₃ : ∀ᵐ ω ∂X.law, regular (X.N ω) ∧ (∀ i, ¬ ring (X.N ω) i (X.physical e)) ∧ _ :=
      (regular_all X).and ((quiet_all X (X.physical e)).and hG)
    filter_upwards [copies_axis X, Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae h₃]
      with w hw ⟨g₁, g₂, g₃⟩ hx
    by_contra hcon
    have hle : G (slabRecord X e t w.2) ≤ 0 + ((n:ℝ) + 1) := by
      rw [zero_add]; exact not_lt.1 hcon
    exact over_motion (u := Cell.stored X.N X.B w.1) g₁ g₂ he ht0 hA0 hc
      (fun cs x y q h hy l hl p hs => ((g₃ cs x y q h hy).1 l hl false p hs).trans hle)
      (((hT n).2 _ hw).1 hx)
  obtain ⟨hi, hb, hae⟩ := Tilted.two_level (μ := filmMeasure X) hE.1 (fun n => (hT n).1) (K := 0)
    (b₀ := 0) hτ hF measureReal_le_one hTb
  refine ⟨Tilted.twoLevel τ 0 0 E T, Tilted.twoLevel_meas _ _ _ hE.1 fun n => (hT n).1, ?_, hi, hb,
    ?_⟩
  · intro Y Y' hY hY' hYY
    have h : ∀ u, Ov u Y ↔ Ov u Y' := fun u =>
      Tilted.over_iff panelShift (div_nonneg ht0 X.pos.le) fun r hr z =>
        hYY (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ z (mem_univ _)
    exact Tilted.twoLevel_congr _ _ _ ((hE.2 Y hY).trans ((h _).trans (hE.2 Y' hY').symm))
      fun n => ((hT n).2 Y hY).trans ((h _).trans ((hT n).2 Y' hY').symm)
  · filter_upwards [ae_of_ae_map (copies_meas X).aemeasurable hae, copies_axis X]
      with w hω hreg p hp hz
    have := hω ((0 * p.displacement + c / (X.d * A) * |(p.displacement:ℝ)| -
      p.cost (launchSpeed X)) / (A / X.d)) (fun h => (hE.2 _ hreg).mpr ⟨p, hp, hz, h⟩)
      fun n hn => ((hT n).2 _ hreg).mpr ⟨p, hp, hz, hn⟩
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring

/-- If every pair of bins is joined with a small probability, then a return with many successful
intervals is unlikely. The bound p₀ does not depend on the fraction or on the peak r. -/
theorem rare (hmot : UniformMotion.{v}) : ∃ p₀ s₁ : ℝ, 0 < p₀ ∧ 1 ≤ s₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₁ ≤ s → IsScale X s A →
      ∀ N : ℕ, 1 ≤ N → ∀ (E r : ℝ) (y : ℤ), 0 ≤ E →
        (∀ j < N, ∀ i i' : ℤ, (filmMeasure X).real (hit (flat A) (launchSpeed X)
          (-(X.physical (E + N * s) : ℝ)) (s / X.α) r y j i i') ≤ p₀) →
        (X.law.prod X.law).real {w | Good (flat (A / X.d)) (launchSpeed X)
          (-(X.physical (E + N * s) : ℝ)) (s / X.α) r y N (copies X w)} ≤ Real.exp (-1) := by
  classical
  obtain ⟨c, τ, C, t₀, hc, hτ, hC, ht₀, hvar⟩ := bin_var hmot
  let τ' := 2 * c * τ
  have hτ' : 0 < τ' := by positivity
  obtain ⟨K, hK, hunion⟩ := Common.penalized_union hτ' (show 0 < 2 * C + 3 by positivity) 0
  let Λ := 2 * K + 1 / (4 * c) + 1
  have hΛ : 0 < Λ := by positivity
  refine ⟨Real.exp (-(2 * τ' * Λ)), t₀, Real.exp_pos _, ht₀, ?_⟩
  intro S _ X s A hs hA N hN E r y hE hp
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hA2 : 0 < A ^ 2 := by positivity
  have hW : 1 ≤ (flat A).W (s / X.α) := one_le_pow₀ hA.1
  have hs0 : 0 < s := by linarith
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hsα : 0 < s / X.α := div_pos hs0 hα
  set a : ℝ := -(X.physical (E + N * s) : ℝ) with ha
  set v := launchSpeed X
  -- the interval j of the film has the ages from E + (N - 1 - j) s
  have age : ∀ j : Fin N, 0 ≤ E + ((N:ℝ) - (j:ℕ) - 1) * s ∧
      -(X.physical (E + ((N:ℝ) - (j:ℕ) - 1) * s + s) : ℝ) = a + (j:ℕ) * (s / X.α) := by
    intro j
    have h₁ : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    have h₂ : 0 ≤ ((N:ℝ) - (j:ℕ) - 1) * s := mul_nonneg (by linarith) hs0.le
    refine ⟨by linarith, ?_⟩
    rw [ha, physical_coe (by linarith), physical_coe (by positivity)]
    field_simp
    ring
  have hb₀ : ∀ (j : Fin N) (i : ℤ), ∃ Z : Cell.AxisZ → ℝ, Measurable Z ∧
      (Region.mk (a + (j:ℕ) * (s / X.α)) (a + (j:ℕ) * (s / X.α) + s / X.α) univ).Local Z ∧
      Integrable (fun Y => Real.exp (τ * Z Y)) (filmMeasure X) ∧
      (∫ Y, Real.exp (τ * Z Y) ∂filmMeasure X) ≤ C ∧
      ∀ᵐ w ∂X.law.prod X.law, ∀ p : History,
        panel (a + (j:ℕ) * (s / X.α)) (s / X.α) (copies X w) p →
        (p.start:ℝ) ∈ Ico ((y + i * ⌈A ^ 2⌉ : ℤ) : ℝ) ((y + i * ⌈A ^ 2⌉ : ℤ) + A ^ 2) →
          c * |(p.displacement:ℝ)| / A ^ 2 - X.d * p.cost v / A ≤ Z (copies X w) := by
    intro j i
    obtain ⟨h₁, h₂⟩ := age j
    have := hvar S X s A hs hA _ ((y + i * ⌈A ^ 2⌉ : ℤ) : ℝ) h₁
    rwa [h₂] at this
  choose Z mZ lZ iZ cZ bZ using hb₀
  let H := fun (j : ℕ) (i i' : ℤ) => hit (flat A) v a (s / X.α) r y j i i'
  let V : Fin N → ℤ → ℤ → Cell.AxisZ → ℝ := fun j i i' Y =>
    Z j i Y / (2 * c) / 4 + (H j i i').indicator (fun _ => Λ) Y
  have mV : ∀ j i i', Measurable (V j i i') := fun j i i' =>
    (((mZ j i).div_const _).div_const 4).add
      (measurable_const.indicator (hit_reads _ _ _ _ _ _ _ _ _).1)
  let b (d : Fin N → ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, if h : j < N then d ⟨j, h⟩ else 0
  let F (d : Fin N → ℤ) := {Y | K * N + (1/8) * ∑ j, |(d j:ℝ)| <
    ∑ j : Fin N, V j (b d j) (b d (j.val + 1)) Y}
  have hF (d) : (filmMeasure X).real (F d) ≤ ∏ j, Diameter.binWeight τ' (2 * C + 3) K (d j) := by
    refine Diameter.bin_chernoff hτ' d (Common.consecutive (u := a) (film_clock X) hsα ?_ ?_) ?_
    · exact fun j => mV _ _ _
    · intro j Y Y' hY hY' he
      have h1 := lZ j (b d j) Y Y' hY hY' he
      have h2 := GainPeak.joined_local
        (D := ⟨a + (j:ℕ) * (s / X.α), a + (j:ℕ) * (s / X.α) + s / X.α, univ⟩) le_rfl le_rfl
        subset_rfl (hit_reads (flat A) v a (s / X.α) r y j (b d j) (b d (j.val + 1))) Y Y' hY hY' he
      simp only [V, H, h1, indicator, eq_iff_iff.mp h2]
    · intro j
      have e : ∀ Y, τ' * (Z j (b d j) Y / (2 * c)) = τ * Z j (b d j) Y := fun Y => by
        simp only [τ']; field_simp
      refine moment ((mZ _ _).div_const _) ?_ ?_ (hit_reads _ _ _ _ _ _ _ _ _).1
        (hp _ j.isLt _ _)
      · simpa only [e] using iZ j (b d j)
      · simpa only [e] using cZ j (b d j)
  have hU : (X.law.prod X.law).real (copies X ⁻¹' ⋃ d, F d) ≤ Real.exp (-1) := by
    have h1 := hunion N F hF
    have mF : ∀ d, MeasurableSet (F d) := fun d => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ => mV _ _ _)
    rw [filmMeasure, map_measureReal_apply (copies_meas X) (.iUnion mF)] at h1
    refine h1.trans ?_
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hN))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hU
  filter_upwards [copies_axis X, ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => bZ j i]
    with w hw hbd hx
  obtain ⟨q, x, hx0, hq, hsum, G, hG, hcard, hpeak⟩ := hx
  let i : ℕ → ℤ := fun j => idx (flat A) (s / X.α) y (x j)
  have hi0 : i 0 = 0 := by simp [i, idx, hx0]
  let d (j : Fin N) := i (j.val + 1) - i j
  have hb (n : ℕ) (hn : n ≤ N) : b d n = i n := by
    unfold b
    rw [Finset.sum_congr (g := fun j => i (j + 1) - i j) rfl (fun j hj =>
      dite_eq_left ((Finset.mem_range.mp hj).trans_le hn)), Finset.sum_range_sub, hi0, sub_zero]
  refine mem_iUnion.mpr ⟨d, ?_⟩
  change K * N + (1/8) * ∑ j, |(d j:ℝ)| <
    ∑ j : Fin N, V j (b d j) (b d (j.val + 1)) (copies X w)
  have e1 : ∑ j : Fin N, V j (b d j) (b d (j.val + 1)) (copies X w) =
      ∑ j : Fin N, V j (i j) (i (j.val + 1)) (copies X w) :=
    Finset.sum_congr rfl fun j _ => by rw [hb _ j.isLt.le, hb _ j.isLt]
  rw [e1]
  have m1 : ∀ j : ℕ, x j ∈ bin (flat A) (s / X.α) y (i j) := fun j => idx_mem hW y (x j)
  -- the displacements
  have h1 : ∑ j : Fin N, |(d j:ℝ)| ≤ ∑ j : Fin N,
      (Z j (i j) (copies X w) / c + X.d / (A * c) * (q j).cost v + 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hq1, hq2, hq3⟩ := hq j j.isLt
    have h2 := hbd j (i j) (q j) hq1 (by
      rw [hq2]
      obtain ⟨h3, h4⟩ := m1 j
      rw [flat_W] at h3 h4
      constructor
      · exact_mod_cast h3
      · have h5 : x j ≤ y + i j * ⌈A ^ 2⌉ + ⌈A ^ 2⌉ - 1 := by
          have : (i j + 1) * ⌈A ^ 2⌉ = i j * ⌈A ^ 2⌉ + ⌈A ^ 2⌉ := by ring
          omega
        have h6 : (x j:ℝ) ≤ ((y + i j * ⌈A ^ 2⌉ : ℤ) : ℝ) + ⌈A ^ 2⌉ - 1 := by exact_mod_cast h5
        linarith [Int.ceil_lt_add_one (A ^ 2)])
    have h3 := bins_apart hW (m1 j) (m1 (j.val + 1))
    rw [flat_W] at h3
    rw [History.displacement, hq2, hq3, Int.cast_sub] at h2
    refine h3.trans (add_le_add ?_ le_rfl)
    have h4 : |(x (j.val + 1):ℝ) - x j| / A ^ 2 =
        (c * |(x (j.val + 1):ℝ) - x j| / A ^ 2) / c := by field_simp
    have h5 : Z j (i j) (copies X w) / c + X.d / (A * c) * (q j).cost v =
        (Z j (i j) (copies X w) + X.d * (q j).cost v / A) / c := by field_simp
    rw [h4, h5]
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have h2 : X.d / (A * c) * ∑ j : Fin N, (q j).cost v ≤ N / c := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (q j).cost v) N]
    calc _ ≤ X.d / (A * c) * (N * (A / X.d)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = N / c := by field_simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  -- the charges
  have h3 : ∑ j : Fin N, V j (i j) (i (j.val + 1)) (copies X w) =
      (∑ j : Fin N, Z j (i j) (copies X w)) / (2 * c) / 4 + ∑ j ∈ Finset.range N,
        (H j (i j) (i (j + 1))).indicator (fun _ => Λ) (copies X w) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      (H j (i j) (i (j + 1))).indicator (fun _ => Λ) (copies X w)), Finset.sum_div,
      Finset.sum_div, ← Finset.sum_add_distrib]
  have h4 : (G.card:ℝ) * Λ ≤ ∑ j ∈ Finset.range N,
      (H j (i j) (i (j + 1))).indicator (fun _ => Λ) (copies X w) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG
      fun j _ _ => indicator_nonneg (fun _ _ => hΛ.le) _)
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    obtain ⟨hq1, hq2, hq3⟩ := hq j (Finset.mem_range.mp (hG hj))
    have : copies X w ∈ H j (i j) (i (j + 1)) := ((hit_reads _ _ _ _ _ _ _ _ _).2 _ hw).mpr
      ⟨q j, hq1, hq2 ▸ m1 j, hq3 ▸ m1 (j + 1), fun _ _ => mem_univ _, hpeak j hj⟩
    rw [indicator_of_mem this]
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h5 : (N:ℝ) * Λ ≤ 2 * (G.card * Λ) := by
    calc _ ≤ 2 * G.card * Λ := mul_le_mul_of_nonneg_right hcard hΛ.le
      _ = _ := by ring
  have h6 : (N:ℝ) * Λ = 2 * (K * N) + N / c / 4 + N := by simp only [Λ]; field_simp
  have h7 : (∑ j : Fin N, Z j (i j) (copies X w)) / (2 * c) / 4 =
      (∑ j : Fin N, Z j (i j) (copies X w)) / c / 8 := by ring
  rw [h3, h7]
  linarith

end TetrominoDeposition.Mix.Regain
