/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20. Moving target and endpoint
pieces. Adapted from this repository, Ring.Join.Long (follow_route and long_glue).
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofMesh
public import TetrominoDeposition.Sh.UprightConnectionsProofWalk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- J5, the middle part. The WeightedSelector walk of m steps of length l from x₀ at time `top`
down to `stepEnd top (fun _ => l) m`, following the target y (moving ≤ c W_l/2 per step,
starting within c m W_l/4), carries a route from x₀ to a site w with |y m − w| < ρ, of
weight ≥ m l v − T, except with probability ≤ followK e^{−λρ/W_l} + C^m e^{−(c/B(l))T}. -/
lemma middle_route (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : WeightedSelector.{w} α v B c C t₁ F)
    (hc : 0 < c) (hC : 0 < C) {l top : Time} (hl : t₁ ≤ (l : ℝ)) (hB : 0 < B l) {m : ℕ}
    (hfit : (m : ℝ) * l ≤ top) (y : ℕ → ℝ) (x₀ : ℤ)
    (hy : ∀ i < m, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2)
    (hx : |y 0 - x₀| / B l ^ 2 ≤ c * m / 4) (ρ T : ℝ) :
    P {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), WeightedRoute (N ω) (marks (M ω))
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ r} ≤
      followK c C * ENNReal.ofReal (exp (-(followLam c C * (ρ / B l ^ 2)))) +
        ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B l * T))) := by
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  set lam := followLam c C with hlam
  have hl0 : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ := fun _ => F l with hFs
  set ls : ℕ → Time := fun _ => l with hls
  set Ls : ℕ → ℝ := fun _ => (l : ℝ) * v with hLs
  obtain ⟨hFm, hFc, -⟩ := hS l hl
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
  have mom := fun k τ => choice_moments h hS hl hB hc.le k τ
  have Sf := stage_fail (x₀ := x₀) (Ls := Ls) (y := y) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (pow_pos hB 2) hc (fun i _ τ => (mom (0 + i) τ).1) (fun i hi => by simpa using hy i hi)
    hl0 hlk hlc hx ρ
  have Sc := cost_stage (y := y) (x₀ := x₀) (Ls := Ls) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (div_pos hc hB) (fun i _ τ => (mom (0 + i) τ).2) T
  have Rts := realize_walk h hS (Fs := Fs) (y := y) (x₀ := x₀) (Ls := Ls) (top := top)
    (ls := ls) m hfitS (fun _ _ => rfl) (fun _ _ => hl)
  set X := fun q : Ω × (ℕ → ℝ) => walkG Fs y x₀ Ls (cut top ls) m
    (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) with hX
  have hX0 : ∀ q : Ω × (ℕ → ℝ), walkG Fs y x₀ Ls (cut top ls) 0
      (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) = (x₀, 0) :=
    fun _ => rfl
  have hLsum : ∑ i ∈ Finset.range m, Ls i = (m : ℝ) * ((l : ℝ) * v) := by
    simp [hLs, Finset.sum_const, Finset.card_range]
  rw [← clock_event P]
  have hsub : Prod.fst ⁻¹' {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), WeightedRoute (N ω) (marks (M ω))
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ r} ⊆
      {q | |y 0 - ((walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1 : ℝ)| ≤
            |y 0 - x₀| ∧ ρ ≤ |y (0 + m) - ((X q).1 : ℝ)|} ∪
        {q | T ≤ (walkG Fs y x₀ Ls (cut top ls) (0 + m)
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 -
          (walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2} ∪
        {q | ¬ ∃ cs r, WeightedRoute (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
          (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ r} := by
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
  have hnull : (P.prod coins) {q | ¬ ∃ cs r, WeightedRoute (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
      (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ r} = 0 :=
    ae_iff.mp Rts
  rw [hnull, add_zero]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · simpa [followK, hlam] using Sf
  · simpa using Sc

/-- J5, the deterministic assembly: an end piece over [s, s_h] (route form, from w down to y),
a middle route over (s_h, e_h] from x₀ down to w, and an end piece over [e_h, e] (route form,
from x down to x₀) join x at e to y at s at cost K₁ + T + K₃; the gaps are stays. -/
lemma attach_windows {n : Counts} {m : Bits} {v K₁ K₃ T : ℝ} {s sh eh e : Time} {x x₀ w y : ℤ}
    (hn : regular n) (h2 : sh ≤ eh)
    (bot : InnerConnection n m v s sh w y K₁)
    (mid : ∃ cs q, WeightedRoute n (marks m) sh x₀ (Ioc sh eh) cs w q ∧ v * ((eh : ℝ) - sh) - T ≤ q)
    (top : InnerConnection n m v eh e x x₀ K₃) :
    InnerConnection n m v s e x y (K₁ + T + K₃) := by
  obtain ⟨a1, b1, cs1, q1, ha1, hab1, hb1, r1, hK1⟩ := bot
  obtain ⟨a3, b3, cs3, q3, ha3, hab3, hb3, r3, hK3⟩ := top
  obtain ⟨cs2, q2, r2, hT⟩ := mid
  obtain ⟨csw,pw,rw',hpw⟩ := last_word (route_stay hn m w b1 sh)
  obtain ⟨csx,px,rx,hpx⟩ := last_word (route_stay hn m x₀ eh a3)
  have hlo : b1 ≤ sh := NNReal.coe_le_coe.mp (by linarith)
  have hhi : eh ≤ a3 := NNReal.coe_le_coe.mp (by linarith)
  have o1 : a1 ≤ sh := hab1.trans hlo
  have g1 := join_weighted hab1 hlo rw' r1
  have g2 := join_weighted o1 h2 r2 g1
  have g3 := join_weighted (o1.trans h2) hhi rx g2
  have g4 := join_weighted ((o1.trans h2).trans hhi) hab3 r3 g3
  refine ⟨a1,b3,_,_,ha1,(((o1.trans h2).trans hhi).trans hab3),hb3,g4,?_⟩
  have e1 : v * ((e : ℝ) - s) = v * ((e : ℝ) - eh) + v * ((eh : ℝ) - sh) + v * ((sh : ℝ) - s) := by
    ring
  have hpw' : (0 : ℝ) ≤ pw := by exact_mod_cast hpw
  have hpx' : (0 : ℝ) ≤ px := by exact_mod_cast hpx
  push_cast
  linarith

end TetrominoDeposition.Sh.Upright.Joins
