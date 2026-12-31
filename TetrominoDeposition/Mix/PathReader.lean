/-
Le Chen. Proof: a measurable bound on the record of one interval for all
paths of the interval, their cuts included. The cuts are read at a countable set of times and
the parts through their largest weights, so every test is measurable. The bound of the tail is
any outer bound: the events behind it need not be measurable.
-/
module

public import TetrominoDeposition.Mix.PathPiece
import TetrominoDeposition.Cell.ProbeChoice
import TetrominoDeposition.Cell.PhysicalModulusBridge
import TetrominoDeposition.Cell.PhysicalModulusCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalModulus (route_modSlab_iff good_modSlab)

/-- The largest weight between the two sites over the window is k, read by countably many tests. -/
def hit (w : Window) (x y k : ℤ) : Set (Counts × Marks) :=
  {r | probe w x y k r ∧ ¬ probe w x y (k+1) r}

lemma hit_meas (w : Window) (x y k : ℤ) : MeasurableSet (hit w x y k) :=
  (probe_meas _ _ _ _).inter (probe_meas _ _ _ _).compl

lemma mem_hit {n : Counts} {b : Marks} (hn : good n) {w : Window} {x y k : ℤ} :
    (n, b) ∈ hit w x y k ↔ passage n b w.val.1 w.val.2 x y = ↑k :=
  exact_probe hn

/-- A value of a path on (0, D]: it depends on two cuts, the sites there, the first site and the
number of launches. -/
abbrev Value := Time → Time → ℤ → ℤ → ℤ → ℤ → ℝ

/-- Some path with a first site within B of z has a value above h for two cuts in Q. -/
def Over (Q : Set Time) (D : Time) (z B : ℝ) (F : Value) (h : ℝ) : Set (Counts × Marks) :=
  {r | ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, ∃ (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ D), ∃ x p' p y k₁ k₂ k₃ : ℤ,
    (|(y:ℝ) - z| ≤ B ∧ h < F c₁ c₂ p' p y (k₁ + k₂ + k₃)) ∧
      r ∈ hit ⟨(0, c₁), bot_le⟩ x p' k₁ ∧ r ∈ hit ⟨(c₁, c₂), h₁⟩ p' p k₂ ∧
        r ∈ hit ⟨(c₂, D), h₂⟩ p y k₃}

lemma over_meas {Q : Set Time} (hQ : Q.Countable) (D : Time) (z B : ℝ) (F : Value) (h : ℝ) :
    MeasurableSet (Over Q D z B F h) := by
  have he : Over Q D z B F h = ⋃ c₁ ∈ Q, ⋃ c₂ ∈ Q, ⋃ (h₁ : c₁ ≤ c₂), ⋃ (h₂ : c₂ ≤ D),
      ⋃ (x : ℤ), ⋃ (p' : ℤ), ⋃ (p : ℤ), ⋃ (y : ℤ), ⋃ (k₁ : ℤ), ⋃ (k₂ : ℤ), ⋃ (k₃ : ℤ),
        {_r | |(y:ℝ) - z| ≤ B ∧ h < F c₁ c₂ p' p y (k₁ + k₂ + k₃)} ∩
          (hit ⟨(0, c₁), bot_le⟩ x p' k₁ ∩ (hit ⟨(c₁, c₂), h₁⟩ p' p k₂ ∩
            hit ⟨(c₂, D), h₂⟩ p y k₃)) := by
    ext r
    simp only [Over, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [he]
  refine .biUnion hQ fun c₁ _ => .biUnion hQ fun c₂ _ => .iUnion fun h₁ => .iUnion fun h₂ =>
    .iUnion fun x => .iUnion fun p' => .iUnion fun p => .iUnion fun y => .iUnion fun k₁ =>
      .iUnion fun k₂ => .iUnion fun k₃ => ?_
  exact (MeasurableSet.const _).inter
    ((hit_meas _ _ _ _).inter ((hit_meas _ _ _ _).inter (hit_meas _ _ _ _)))

lemma over_anti {Q : Set Time} {D : Time} {z B : ℝ} {F : Value} {h h' : ℝ} (hh : h ≤ h') :
    Over Q D z B F h' ⊆ Over Q D z B F h := by
  rintro r ⟨c₁, q₁, c₂, q₂, h₁, h₂, x, p', p, y, k₁, k₂, k₃, ⟨hy, hF⟩, hr⟩
  exact ⟨c₁, q₁, c₂, q₂, h₁, h₂, x, p', p, y, k₁, k₂, k₃, ⟨hy, hh.trans_lt hF⟩, hr⟩

variable {n : Counts} {b : Marks} {w D : Time} {Q : Set Time} {z B h : ℝ} {F : Value}

/-- The record of (w, w+D] exceeds h only if three joined paths of the clocks do. -/
lemma path_of_over (hn : good n) (hr : modSlab n b w (w+D) ∈ Over Q D z B F h) :
    ∃ c₁ c₂ : Time, c₁ ≤ c₂ ∧ c₂ ≤ D ∧ ∃ (x p' p y q₁ q₂ q₃ : ℤ) (l₁ l₂ l₃ : List ℤ),
      |(y:ℝ) - z| ≤ B ∧ h < F c₁ c₂ p' p y (q₁ + q₂ + q₃) ∧
        Route n b w p' (Ioc w (w+c₁)) l₁ x q₁ ∧
          Route n b (w+c₁) p (Ioc (w+c₁) (w+c₂)) l₂ p' q₂ ∧
            Route n b (w+c₂) y (Ioc (w+c₂) (w+D)) l₃ p q₃ := by
  obtain ⟨c₁, -, c₂, -, h₁, h₂, x, p', p, y, k₁, k₂, k₃, ⟨hy, hF⟩, r₁, r₂, r₃⟩ := hr
  have hg := good_modSlab hn b w (w+D)
  have key : ∀ {v : Window} {x y k : ℤ}, v.val.2 ≤ D → modSlab n b w (w+D) ∈ hit v x y k →
      ∃ l, Route n b (w + v.val.1) y (Ioc (w + v.val.1) (w + v.val.2)) l x k := by
    intro v x y k hv hk
    obtain ⟨l, hl⟩ := ((passage_coe hg v.property).1 ((mem_hit hg).1 hk)).1
    exact ⟨l, (route_modSlab_iff hn b w D _ _ hv).1 hl⟩
  obtain ⟨l₁, r₁⟩ := key (h₁.trans h₂) r₁
  obtain ⟨l₂, r₂⟩ := key h₂ r₂
  obtain ⟨l₃, r₃⟩ := key le_rfl r₃
  simp only [add_zero] at r₁
  exact ⟨c₁, c₂, h₁, h₂, x, p', p, y, k₁, k₂, k₃, l₁, l₂, l₃, hy, hF, r₁, r₂, r₃⟩

/-- Three joined paths of the clocks, cut in Q, are seen by the record. The value does not
decrease when the number of launches grows. -/
lemma over_of_path (hn : good n) {c₁ c₂ : Time} (hF : ∀ p' p y, Monotone (F c₁ c₂ p' p y))
    (q₁ : c₁ ∈ Q) (q₂ : c₂ ∈ Q) (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ D) {x p' p y a₁ a₂ a₃ : ℤ}
    {l₁ l₂ l₃ : List ℤ} (hy : |(y:ℝ) - z| ≤ B) (hh : h < F c₁ c₂ p' p y (a₁ + a₂ + a₃))
    (r₁ : Route n b w p' (Ioc w (w+c₁)) l₁ x a₁)
    (r₂ : Route n b (w+c₁) p (Ioc (w+c₁) (w+c₂)) l₂ p' a₂)
    (r₃ : Route n b (w+c₂) y (Ioc (w+c₂) (w+D)) l₃ p a₃) :
    modSlab n b w (w+D) ∈ Over Q D z B F h := by
  have hg := good_modSlab hn b w (w+D)
  have key : ∀ (v : Window) {x y a : ℤ} {l : List ℤ}, v.val.2 ≤ D →
      Route n b (w + v.val.1) y (Ioc (w + v.val.1) (w + v.val.2)) l x a →
        ∃ k, a ≤ k ∧ modSlab n b w (w+D) ∈ hit v x y k := by
    intro v x y a l hv hl
    have hq : a ∈ weightsAt (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 v.val.1 v.val.2 x y :=
      ⟨l, (route_modSlab_iff hn b w D _ _ hv).2 hl⟩
    have hb := best_weight hg v.property hq
    obtain ⟨k, hk, -⟩ := optimal_weight hg v.property (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb)
    rw [hk] at hb
    exact ⟨k, WithBot.coe_le_coe.1 hb, (mem_hit hg).2 hk⟩
  obtain ⟨k₁, e₁, t₁⟩ := key ⟨(0, c₁), bot_le⟩ (h₁.trans h₂) (by simpa only [add_zero] using r₁)
  obtain ⟨k₂, e₂, t₂⟩ := key ⟨(c₁, c₂), h₁⟩ h₂ r₂
  obtain ⟨k₃, e₃, t₃⟩ := key ⟨(c₂, D), h₂⟩ le_rfl r₃
  exact ⟨c₁, q₁, c₂, q₂, h₁, h₂, x, p', p, y, k₁, k₂, k₃,
    ⟨hy, hh.trans_le (hF p' p y (by omega))⟩, t₁, t₂, t₃⟩

/-- **The reader.** If the tests at the levels δ k fail with probability at most C exp(-s k), one
measurable function of the record bounds every value, with an exponential tail. -/
theorem reader {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Counts × Marks} {δ s C : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (T : ℝ → Set (Counts × Marks)) (hT : ∀ h, MeasurableSet (T h))
    (hP : ∀ k : ℕ, P.real {ω | R ω ∈ T (δ * k)} ≤ C * Real.exp (-(s * k))) :
    ∃ G : Counts × Marks → ℝ, Measurable G ∧ (∀ r, 0 ≤ G r) ∧
      (∀ h : ℝ, 0 ≤ h → P.real {ω | h < G (R ω)} ≤ C * Real.exp s * Real.exp (-(s / δ * h))) ∧
        ∀ᵐ ω ∂P, R ω ∉ T (G (R ω)) := by
  classical
  let U : ℕ → Set (Counts × Marks) := fun k => (T (δ * k))ᶜ ∪ ⋂ j : ℕ, T (δ * j)
  have hU : ∀ k, MeasurableSet (U k) := fun k =>
    (hT _).compl.union (MeasurableSet.iInter fun j => hT _)
  have hex : ∀ r, ∃ k, r ∈ U k := fun r => by
    by_cases h : r ∈ ⋂ j : ℕ, T (δ * j)
    · exact ⟨0, .inr h⟩
    · simp only [mem_iInter, not_forall] at h
      exact h.imp fun k hk => .inl hk
  let N : Counts × Marks → ℕ := fun r => Nat.find (hex r)
  have hN : Measurable N := measurable_find hex hU
  refine ⟨fun r => δ * N r, (measurable_from_nat.comp hN).const_mul δ, fun r => by positivity,
    fun h hh => ?_, ?_⟩
  · have hsub : {ω | h < δ * N (R ω)} ⊆ {ω | R ω ∈ T (δ * ⌊h / δ⌋₊)} := by
      intro ω hω
      have hk : ⌊h / δ⌋₊ < N (R ω) := by
        have h₁ := Nat.floor_le (show 0 ≤ h / δ by positivity)
        have h₂ : h / δ < N (R ω) := (div_lt_iff₀' hδ).2 hω
        exact_mod_cast h₁.trans_lt h₂
      have := Nat.find_min (hex (R ω)) hk
      by_contra hc
      exact this (.inl hc)
    refine (measureReal_mono hsub).trans ((hP _).trans ?_)
    have hC : 0 ≤ C := by
      have := measureReal_nonneg.trans (hP 0)
      simpa using this
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have := Nat.lt_floor_add_one (h / δ)
    have h₂ := mul_le_mul_of_nonneg_left this.le hs.le
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  · have hsub (k : ℕ) : {ω | R ω ∈ ⋂ j : ℕ, T (δ * j)} ⊆ {ω | R ω ∈ T (δ * k)} :=
      fun ω hω => mem_iInter.1 hω k
    have hzero : P.real {ω | R ω ∈ ⋂ j : ℕ, T (δ * j)} = 0 := by
      refine le_antisymm (ge_of_tendsto' (x := Filter.atTop)
        (f := fun k : ℕ => C * Real.exp (-(s * k))) ?_ fun k =>
          (measureReal_mono (hsub k)).trans (hP k)) measureReal_nonneg
      have h₁ : Filter.Tendsto (fun k : ℕ => Real.exp (-(s * k))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
      simpa using h₁.const_mul C
    have hae : ∀ᵐ ω ∂P, R ω ∉ ⋂ j : ℕ, T (δ * j) := by
      rw [measureReal_eq_zero_iff] at hzero
      exact measure_eq_zero_iff_ae_notMem.1 hzero
    filter_upwards [hae] with ω hω
    exact (Nat.find_spec (hex (R ω))).resolve_right hω

end TetrominoDeposition.Mix.PathMotion
