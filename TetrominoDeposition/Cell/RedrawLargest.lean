/-
Le Chen. Redraw proof, the abstract parts of the summation: the largest failed level, the
count of the entries whose gate is open, and boxes as strips. Book, Chapter 15 (the largest
failure).
-/
module

public import TetrominoDeposition.Cell.ReplayChance

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

open scoped Classical ENNReal

/-! ### Boxes as strips -/

/-- The sites within ρ of ζ. -/
def sitesIn (ζ : ℤ) (ρ : ℝ) : Finset ℤ := Finset.Icc ⌈(ζ:ℝ) - ρ⌉ ⌊(ζ:ℝ) + ρ⌋

lemma mem_sitesIn {ζ j : ℤ} {ρ : ℝ} : j ∈ sitesIn ζ ρ ↔ |(j:ℝ) - ζ| ≤ ρ := by
  rw [sitesIn, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma box_strip (t l : Time) (ζ : ℤ) (ρ : ℝ) :
    box t l ζ ρ = strip (sitesIn ζ ρ : Set ℤ) (t - l) t := by
  funext p
  ext v
  exact and_congr_left' (by rw [Finset.mem_coe, mem_sitesIn])

lemma card_sitesIn (ζ : ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ((sitesIn ζ ρ).card : ℝ) ≤ 2*ρ + 1 := by
  have h₁ : ((sitesIn ζ ρ).card : ℤ) = max (⌊(ζ:ℝ) + ρ⌋ + 1 - ⌈(ζ:ℝ) - ρ⌉) 0 := by
    rw [sitesIn, Int.card_Icc, Int.toNat_eq_max]
  have h₂ : (((sitesIn ζ ρ).card : ℤ) : ℝ) ≤ 2*ρ + 1 := by
    rw [h₁]
    push_cast
    exact max_le (by linarith [Int.floor_le ((ζ:ℝ) + ρ), Int.le_ceil ((ζ:ℝ) - ρ)]) (by linarith)
  exact_mod_cast h₂

/-! ### The largest failed level -/

/-- If the failures are summable, a failure at level 0 has a largest failed
level, almost surely. -/
theorem largest_failure {β : Type*} [MeasurableSpace β] (ν : Measure β) (Φ : ℕ → Set β)
    (E : Set β) (hs : ∑' J, ν (Φ J) ≠ ∞) :
    ν (E ∩ Φ 0) ≤ ∑' J, ν (E ∩ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}) := by
  have z : ν (limsup Φ atTop) = 0 := measure_limsup_atTop_eq_zero hs
  have sub : E ∩ Φ 0 ⊆ (⋃ J, E ∩ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}) ∪ limsup Φ atTop := by
    rintro x ⟨hE,h0⟩
    by_cases hl : x ∈ limsup Φ atTop
    · exact Or.inr hl
    · left
      rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hl
      obtain ⟨J₀,hJ₀⟩ := hl
      refine mem_iUnion.2 ⟨Nat.findGreatest (fun J => x ∈ Φ J) J₀,
        ⟨hE,Nat.findGreatest_spec (P := fun J => x ∈ Φ J) (Nat.zero_le J₀) h0⟩,fun J' hJ' => ?_⟩
      by_cases g : J' ≤ J₀
      · exact Nat.findGreatest_is_greatest hJ' g
      · exact hJ₀ J' (not_le.1 g).le
  calc ν (E ∩ Φ 0) ≤ ν ((⋃ J, E ∩ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}) ∪ limsup Φ atTop) :=
        measure_mono sub
    _ ≤ ν (⋃ J, E ∩ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}) + ν (limsup Φ atTop) :=
        measure_union_le _ _
    _ ≤ ∑' J, ν (E ∩ Φ J ∩ {x | ∀ J', J < J' → x ∉ Φ J'}) := by
        rw [z, add_zero]; exact measure_iUnion_le _

/-! ### The entries whose gate is open -/

/-- If at most n of the sets B k contain any given point, their parts in A have
total measure at most n times that of A. -/
theorem count_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (B : ℕ → Set Ω)
    (hB : ∀ k, MeasurableSet (B k)) (n : ℕ) (hn : ∀ w, {k | w ∈ B k}.encard ≤ (n : ℕ∞)) :
    ∑' k, μ (B k ∩ A) ≤ n * μ A := by
  have e : ∀ k, μ (B k ∩ A) = ∫⁻ w, (B k).indicator (fun _ => (1:ℝ≥0∞)) w ∂(μ.restrict A) := by
    intro k
    rw [lintegral_indicator_const (hB k), one_mul, Measure.restrict_apply (hB k)]
  simp only [e]
  rw [← lintegral_tsum fun k => (measurable_const.indicator (hB k)).aemeasurable]
  have pt : ∀ w, ∑' k, (B k).indicator (fun _ => (1:ℝ≥0∞)) w ≤ n := by
    intro w
    have e₁ : ∀ k, (B k).indicator (fun _ => (1:ℝ≥0∞)) w =
        {k | w ∈ B k}.indicator (fun _ => (1:ℝ≥0∞)) k := fun k => by
      simp only [indicator_apply, mem_ofPred_eq]
    simp only [e₁]
    rw [← tsum_subtype, ENNReal.tsum_set_one]
    exact (ENat.toENNReal_le.2 (hn w)).trans_eq (by simp)
  calc ∫⁻ w, ∑' k, (B k).indicator (fun _ => (1:ℝ≥0∞)) w ∂(μ.restrict A)
      ≤ ∫⁻ _w, (n:ℝ≥0∞) ∂(μ.restrict A) := lintegral_mono pt
    _ = n * μ A := by rw [lintegral_const, Measure.restrict_apply_univ]

/-! ### A larger allowance -/

lemma countedField_mono (t s : Time) (y a i : ℤ) {h h' : ℝ} (hh : h ≤ h') :
    countedField t s y a i h ⊆ countedField t s y a i h' := by
  intro x hx
  filter_upwards [hx] with q ⟨p,Vs,Vt,hp,hVs,hVt,hC⟩
  refine ⟨p,Vs,Vt,hp,hVs,hVt,?_⟩
  have g := countedBox_shift (c := (h' - h)/2) (fun j => by rw [sub_self, abs_zero]; linarith)
    (fun j => by rw [sub_self, abs_zero]; linarith) hC
  have e : h + 2 * ((h' - h)/2) = h' := by ring
  rwa [e] at g

end Competition

end TetrominoDeposition.Cell
