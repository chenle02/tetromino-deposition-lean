/- Le Chen. III.2, Chapter 20. Adapted from Ring.Join.Long.follow_route for square word
lengths. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Middle
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.WordWalk
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.WordMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Graphical Cell Ring.Join Real

lemma track_of_words {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {f : AnchorPathRule} (hS : AnchorChosenPaths.{u} f v B C c t₁)
    (hc : 0 < c) (hC : 0 < C) : Track.{u} v B c C t₁ := by
  intro Ω _ P _ N hn l top hl hB m hfit y x₀ hy hx ρ T
  let F := readStep f
  let M := fun _ : Ω => full
  have h : MarkedClocks 1 P N M := Mix.plain_clocks hn
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  set lam := followLam c C with hlam
  have hl0 : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ := fun _ => F l with hFs
  set ls : ℕ → Time := fun _ => l with hls
  set Ls : ℕ → ℝ := fun _ => (l : ℝ) * v with hLs
  have hFm := readStep_meas (hS l hl).1
  have hFc := readStep_cut f l
  have hsum : ∀ k, ((∑ i ∈ Finset.range k, ls i : Time) : ℝ) = k * l := fun k => by
    simp [hls, Finset.sum_const, Finset.card_range]
  have hfitS : ∑ i ∈ Finset.range m, ls i ≤ top := by
    rw [← NNReal.coe_le_coe, hsum]; exact hfit
  have tile : ∀ i < m, ∀ j < 0 + i, cut top ls (0 + i) + ls (0 + i) ≤ cut top ls j := by
    intro i hi j hj
    refine cut_tile ?_ j (by simpa using hj)
    rw [← NNReal.coe_le_coe, hsum]
    have : ((0 + i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show 0 + i + 1 ≤ m by omega)
    nlinarith [l.coe_nonneg]
  have mom := fun k τ => step_moments hn hS hl hB hc.le k τ
  have Sf := stage_fail (x₀ := x₀) (Ls := Ls) (y := y) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (pow_pos hB 2) hc (fun i _ τ => (mom (0 + i) τ).1) (fun i hi => by simpa using hy i hi)
    hl0 hlk hlc hx ρ
  have Sc := cost_stage (y := y) (x₀ := x₀) (Ls := Ls) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (div_pos hc hB) (fun i _ τ => (mom (0 + i) τ).2) T
  have Rts := realize_words hn hS hl (y := y) (x₀ := x₀) (Ls := Ls) (top := top)
    m hfitS
  set X := fun q : Ω × (ℕ → ℝ) => walkG Fs y x₀ Ls (cut top ls) m
    (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) with hX
  have hX0 : ∀ q : Ω × (ℕ → ℝ), walkG Fs y x₀ Ls (cut top ls) 0
      (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) = (x₀, 0) :=
    fun _ => rfl
  have hLsum : ∑ i ∈ Finset.range m, Ls i = (m : ℝ) * ((l : ℝ) * v) := by
    simp [hLs, Finset.sum_const, Finset.card_range]
  rw [← clock_event P]
  have hsub : Prod.fst ⁻¹' {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), Route (N ω) (marks (M ω))
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ cs.length} ⊆
      {q | |y 0 - ((walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1 : ℝ)| ≤
            |y 0 - x₀| ∧ ρ ≤ |y (0 + m) - ((X q).1 : ℝ)|} ∪
        {q | T ≤ (walkG Fs y x₀ Ls (cut top ls) (0 + m)
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 -
          (walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2} ∪
        {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
          (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ cs.length} := by
    intro q hq
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le, not_not, hX0,
      zero_add] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    obtain ⟨cs, r, hr, hrr⟩ := h3
    apply hq
    refine ⟨(X q).1, cs, r, hr, h1 le_rfl, ?_⟩
    rw [hLsum] at hrr
    simp only [sub_zero] at h2
    linarith
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  have hnull : (P.prod coins) {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
      (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ cs.length} = 0 :=
    ae_iff.mp Rts
  rw [hnull, add_zero]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · simpa [followK, hlam] using Sf
  · simpa using Sc

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
