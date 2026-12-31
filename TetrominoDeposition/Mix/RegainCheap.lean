/-
Le Chen. L:mix-n-55, Step 1: no pair of bins is joined at a small greatest cost with a
probability above p₀. Otherwise the paths stay in a box, many repeats (L:mix-repeat) join the
bins almost surely at a cost below the shortfall of L:mix-a9, and the shortfall forbids it.
Its free end makes the way back unnecessary. All constants are common to all fractions. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RegainRare
public import TetrominoDeposition.Mix.LossProof
public import TetrominoDeposition.Mix.GainProof
public import TetrominoDeposition.Mix.RepeatSupply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Regain

open Graphical (Time Route regular ring good)
open Ages (Diagram)
open Shells Shells.PassageAgreement Shells.GainBins Shells.GainReturn
open Shells.Common (site_bounds)
open Shells.Diameter (panel)
open Shells.Free (bin)
open Repeated

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {ω : S} {u : Cell.RecordZ}
  {e s A : ℝ} {p : History}

lemma near_connected (z R : ℝ) : (sitesNear z R).OrdConnected := by
  refine ⟨fun i hi j hj k hk => ?_⟩
  obtain ⟨h1, -⟩ := abs_le.mp (show |(i:ℝ) - z| ≤ R from hi)
  obtain ⟨-, h2⟩ := abs_le.mp (show |(j:ℝ) - z| ≤ R from hj)
  have h3 : (i:ℝ) ≤ k := by exact_mod_cast hk.1
  have h4 : (k:ℝ) ≤ j := by exact_mod_cast hk.2
  change |(k:ℝ) - z| ≤ R
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A bin is within A² of its first site. -/
lemma bin_near {s' : ℝ} {y i x : ℤ} (hx : x ∈ bin (flat A) s' y i) :
    |(x:ℝ) - (y + i * ⌈A ^ 2⌉ : ℤ)| ≤ A ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  rw [flat_W] at h1 h2
  have h3 : x ≤ y + i * ⌈A ^ 2⌉ + ⌈A ^ 2⌉ - 1 := by
    have : (i + 1) * ⌈A ^ 2⌉ = i * ⌈A ^ 2⌉ + ⌈A ^ 2⌉ := by ring
    omega
  have h4 : ((y + i * ⌈A ^ 2⌉ : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
  have h5 : (x:ℝ) ≤ ((y + i * ⌈A ^ 2⌉ : ℤ) : ℝ) + ⌈A ^ 2⌉ - 1 := by exact_mod_cast h3
  rw [abs_of_nonneg (by linarith)]
  linarith [Int.ceil_lt_add_one (A ^ 2)]

/-- A cheap path of the film stays in the box of the test. -/
lemma stays_panel (hn : regular (X.N ω)) (he : 0 ≤ e) (hs : 0 ≤ s) {K : ℝ} {U J : Set ℤ}
    (h : Cell.fieldOf (X.N ω) (X.B ω) ∈ staysTest X e s K U J)
    (hp : panel (-(X.physical (e + s) : ℝ)) (s / X.α) (axis (X.N ω) (X.B ω) u) p)
    (hU : p.start ∈ U) (hK : X.d * p.cost (launchSpeed X) ≤ K) : p.Confined none J := by
  have hr := panel_route hn he hs hp
  rw [panel_cost hp] at hK
  rw [X.physical_add he hs] at hr
  exact (confined_seen hn ((panel_ends he hs).1 hp) J).2
    ((allSeen_read hn).1 h _ _ _ _ ⟨_, hr, rfl⟩ hU hK)

/-- The shortfall bounds the cost of every path of the film that starts near the centre. -/
lemma shortfall_path {δ η D : ℝ} {z : ℤ} (hn : good (X.N ω)) (he : 0 ≤ e) (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hη : 0 ≤ η) (h : ω ∈ shortfallOn X e s A δ η D z)
    (hp : panel (-(X.physical (e + s) : ℝ)) (s / X.α) (axis (X.N ω) (X.B ω) u) p)
    (hx : |(p.start:ℝ) - z| ≤ D * A ^ 2) : δ * A ≤ X.d * p.cost (launchSpeed X) := by
  have := shortfall_panel X hn he hs hA hη h hx ⟨_, panel_route hn.1 he hs hp, rfl⟩
  rw [panel_cost hp, pathCost]
  linarith

end OneDiagram

/-- **Step 1.** No pair of bins is joined at a small cost with a probability above p₀. -/
theorem unlikely (hmot : UniformMotion.{v}) (hloss : UniformShortfall.{v})
    (hrep : UniformRepeat.{v}) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ η s₁ : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ s₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₁ ≤ s → IsScale X s A →
      ∀ (e a : ℝ) (j : ℕ), 0 ≤ e → a + j * (s / X.α) = -(X.physical (e + s) : ℝ) →
        ∀ y i i' : ℤ, (filmMeasure X).real
          (hit (flat A) (launchSpeed X) a (s / X.α) (η * A / X.d) y j i i') ≤ p₀ := by
  obtain ⟨δ, η', s₂, hδ, hη', hs₂, hloss⟩ := hloss
  obtain ⟨c, hc0, hloss⟩ := hloss 1 le_rfl
  obtain ⟨D₀, s₃, hD₀, hs₃, hstay⟩ := stays_likely hmot one_pos one_pos
    (show 0 < p₀ / 2 by positivity)
  let D₁ := max D₀ 1
  have hD₁ : 1 ≤ D₁ := le_max_right _ _
  let q₀ := min (p₀ / 2) (1 / 2)
  have hq₀ : 0 < q₀ := lt_min (by positivity) (by norm_num)
  have hq₁ : q₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < c / 4 by positivity)
    (show 1 - q₀ < 1 by linarith)
  have hk' : (1 - q₀) ^ (k + 1) ≤ c / 4 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)).trans hk.le
  obtain ⟨K, hK, hrep⟩ := hrep (k + 1) (Nat.le_add_left 1 k)
  let η := min 1 (δ / (2 * K))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hKη : K * η < δ := by
    have h1 : K * η ≤ K * (δ / (2 * K)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h2 : K * (δ / (2 * K)) = δ / 2 := by field_simp
    linarith
  obtain ⟨s₄, hs₄, hrep⟩ := hrep η D₁ D₁ (c / 4) hη (by linarith) le_rfl (by positivity)
  refine ⟨η, max (max s₂ s₃) s₄, hη, hη1, hs₂.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro S _ X s A hs hA e a j he haj y i i'
  by_contra! hp
  have hs2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs3 : s₃ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hs4 : s₄ ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hA1 : 1 ≤ A := hA.1
  have hA0 : 0 < A := by linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  let z : ℤ := y + i * ⌈A ^ 2⌉
  let J := sitesNear z (D₁ * A ^ 2)
  let U := bin (flat A) (s / X.α) y i
  let W := bin (flat A) (s / X.α) y i'
  have start : ∀ x ∈ U, |(x:ℝ) - z| ≤ 1 * A ^ 2 := fun x hx => by
    rw [one_mul]; exact bin_near hx
  have hUJ : U ⊆ J := fun x hx =>
    (start x hx).trans (mul_le_mul_of_nonneg_right hD₁ (by positivity))
  let B := W ∩ J
  have hreg : ∀ᵐ ω ∂X.law, good (X.N ω) :=
    (Cell.search_event X.clocks.1).mono fun _ h => h.1
  have hreg' := Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae hreg
  -- the bins are joined inside the box
  let T := {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ staysTest X e s (1 * A) (sitesNear z (1 * A ^ 2)) J}
  have hT : MeasurableSet T := field_meas_all X (allSeen_meas _ _ _)
  have h0 : 1 - p₀ / 2 ≤ X.law.real T := hstay S X s A hs3 hA e z he J fun x hx =>
    le_trans (show |(x:ℝ) - z| ≤ D₀ * A ^ 2 from hx)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let G := joinedIn X e (e + s) U B J (η * A)
  have hG : NullMeasurableSet G X.law := joined_null X he hs0 _ _ _ _
  have h1 : p₀ / 2 ≤ X.law.real G := by
    have h2 : (filmMeasure X).real
        (hit (flat A) (launchSpeed X) a (s / X.α) (η * A / X.d) y j i i') ≤
        X.law.real G + X.law.real Tᶜ := by
      have hh := hit_reads (flat A) (launchSpeed X) a (s / X.α) (η * A / X.d) y j i i'
      rw [filmMeasure, map_measureReal_apply (copies_meas X) hh.1, ← copy_real X G,
        ← copy_real X Tᶜ]
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        (measureReal_union_le _ _)
      filter_upwards [copies_axis X, joined_film X he hs0.le (η * A) U B J, hreg']
        with w hw h₃ h₄ hx
      by_cases hcc : w.2 ∈ T
      · refine .inl (h₃.1 ?_)
        obtain ⟨p, hp1, hp2, hp3, -, hp4⟩ := (hh.2 _ hw).mp hx
        rw [haj] at hp1
        have hcost : X.d * p.cost (launchSpeed X) ≤ 1 * A := by
          have := (le_div_iff₀' hd).1 (peak_cost (cuttingPlanarity _ hw).1 hp1.1 hp4)
          exact this.trans (mul_le_mul_of_nonneg_right hη1 hA0.le)
        have hconf := stays_panel (u := Cell.stored X.N X.B w.1) h₄.1 he hs0.le hcc hp1
          (start _ hp2) hcost
        exact ⟨p, hp1, hp2, ⟨hp3, hconf _ ⟨hp1.1.2.1, hp1.1.2.2.1, le_rfl⟩⟩, hconf, hp4⟩
      · exact .inr hcc
    have h3 := probReal_compl_eq_one_sub (μ := X.law) hT
    linarith
  have hBne : B.Nonempty := by
    by_contra hne
    have : G = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨-, -, y', hy', -⟩ := hω (Ioc (X.physical e) (X.physical (e + s)))
        ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
      exact hne ⟨y', hy'⟩
    rw [this, measureReal_empty] at h1
    linarith
  have hUne : U.Nonempty := by
    have hm : 0 < ⌈A ^ 2⌉ := Int.ceil_pos.mpr (by linarith)
    refine ⟨z, le_rfl, ?_⟩
    have : (i + 1) * ⌈A ^ 2⌉ = i * ⌈A ^ 2⌉ + ⌈A ^ 2⌉ := by ring
    rw [flat_W]
    simp only [z]; omega
  have h2 : X.law.real Gᶜ ≤ 1 - q₀ := by
    rw [probReal_compl_eq_one_sub₀ hG]
    linarith [min_le_left (p₀ / 2) (1 / 2)]
  obtain ⟨-, -, h3⟩ := hrep S X s A hs4 hA e z U B J he hUne hBne hUJ inter_subset_right
    (near_connected _ _) hUJ inter_subset_right subset_rfl
  have h4 := (pow_le_pow_left₀ measureReal_nonneg h2 (k + 1)).trans hk'
  -- the shortfall forbids the join
  have h5 : c ≤ X.law.real (joinedIn X e (e + s) U B univ (K * (η * A)))ᶜ := by
    refine (hloss S X s A hs2 hA e z he).2.trans ?_
    rw [← copy_real X, ← copy_real X]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [copies_axis X, joined_film X he hs0.le (K * (η * A)) U B univ, hreg']
      with w hw h₃ h₄ hx hj
    obtain ⟨p, hp1, hp2, -, -, hp4⟩ := h₃.2 hj
    have h6 := shortfall_path (u := Cell.stored X.N X.B w.1) h₄ he hs0.le hA0.le hη'.le hx hp1
      (start _ hp2)
    have h7 := (le_div_iff₀' hd).1 (peak_cost (cuttingPlanarity _ hw).1 hp1.1 hp4)
    have h8 := mul_lt_mul_of_pos_right hKη hA0
    linarith
  linarith

end TetrominoDeposition.Mix.Regain
