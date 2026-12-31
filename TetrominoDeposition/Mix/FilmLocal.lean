/-
Le Chen. L:mix-repeat, the local estimates. On the event of L:mix-cost the pieces of a path of
the film have the lower and the upper price of the cut dual cost, in sticky lengths. The paths
over the whole window stay near their starting site on the event of the redraw bound
(L:mix-redraw). This is `Local` for the film, with an error that does not contain the speed of
the film. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmCalm
public import TetrominoDeposition.Mix.CostTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Mix.Repeated

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.PassageAgreement
open Bridge (clock clock_eq)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S} {u : Cell.RecordZ}
  {p : History} {a c : Layer} {A T A₀ B₀ : Time}

/-- The cut dual cost in the units of the film: the sticky length is α l and the sticky cost is
the cost times √α. A path from x to y has the displacement y - x. -/
def filmCharge (qs lam l z : ℝ) : ℝ :=
  X.α * l * cutDual X qs lam (-z / (X.α * l)) / X.d

variable {X} in
/-- A path between two layers is a piece in the sense of the cost bounds. -/
lemma piece_on (hn : regular (X.N ω)) (hp : p.Across (axis (X.N ω) (X.B ω) u) none a c)
    (ha : a = pre (clock X T) ∨ a = post (clock X T))
    (hc : c = pre (clock X A) ∨ c = post (clock X A)) :
    Between X A T (span a c) ∧
      ∃ V, pieceOn X A (span a c) p.start p.finish p.reward V ω := by
  rw [← clock_eq] at ha hc
  have a₁ : pre (X.physical T) ≤ a ∧ a ≤ post (X.physical T) := by
    rcases ha with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have b₁ : pre (X.physical A) ≤ c ∧ c ≤ post (X.physical A) := by
    rcases hc with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  refine ⟨⟨fun t ht => ⟨a₁.2.trans (post_le_pre.2 ht.2), (post_le_pre.2 ht.1).trans b₁.1⟩,
    fun t ht => ⟨post_le_post.1 (ht.2.trans b₁.2), pre_le_pre.1 (a₁.1.trans ht.1)⟩⟩, ?_⟩
  obtain ⟨z, q₁, q₂, c₁, c₂, g₁, g₂, -, g₃⟩ := steps_of_path hn hp hc
  exact ⟨_, z, q₁, q₂, _, _, ⟨c₁, g₁, rfl⟩, ⟨c₂, g₂, rfl⟩, g₃, rfl⟩

variable {X} in
/-- The cost of a path between two layers, in sticky units. -/
lemma cost_path (hp : p.Across (axis (X.N ω) (X.B ω) u) none a c)
    (ha : a = pre (clock X T) ∨ a = post (clock X T))
    (hc : c = pre (clock X A) ∨ c = post (clock X A)) :
    X.d * p.cost (launchSpeed X) = pathCost X (T - A) p.reward := by
  rw [← cost_scale, History.cost, History.duration, hp.2.1, hp.2.2, time_of ha, time_of hc,
    Bridge.clock_coe, Bridge.clock_coe]
  congr 3
  ring

variable {W : ℝ → ℝ} {t₀ qs lam ε C b s z R₁ Λ E₁ : ℝ} {k : ℕ}

/-- The budget is bounded for one end near z. -/
lemma budget_bound (hb : 1 ≤ b) (hs : 0 ≤ s)
    (hΛ : b + Real.log (2 + s) + Real.log (2 + R₁ / W (max s t₀) ^ 2) ≤ Λ) {h : ℝ} {x y : ℤ}
    (hx : |(x:ℝ) - z| ≤ R₁) :
    0 ≤ costBudget W t₀ s b z h x y ∧ costBudget W t₀ s b z h x y ≤ Λ := by
  have h1 : (0:ℝ) < max 1 h := lt_max_of_lt_left one_pos
  have h2 : s / max 1 h ≤ s := div_le_self hs (le_max_left _ _)
  have h3 : 0 ≤ s / max 1 h := by positivity
  have h4 : 0 ≤ min |(x:ℝ) - z| |(y:ℝ) - z| / W (max s t₀) ^ 2 := by positivity
  have h5 : min |(x:ℝ) - z| |(y:ℝ) - z| / W (max s t₀) ^ 2 ≤ R₁ / W (max s t₀) ^ 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans hx) (sq_nonneg _)
  have l1 := Real.log_nonneg (by linarith : 1 ≤ 2 + s / max 1 h)
  have l2 := Real.log_nonneg
    (by linarith : 1 ≤ 2 + min |(x:ℝ) - z| |(y:ℝ) - z| / W (max s t₀) ^ 2)
  have l3 := Real.log_le_log (by linarith) (by linarith : 2 + s / max 1 h ≤ 2 + s)
  have l4 := Real.log_le_log (by linarith)
    (by linarith : 2 + min |(x:ℝ) - z| |(y:ℝ) - z| / W (max s t₀) ^ 2 ≤
      2 + R₁ / W (max s t₀) ^ 2)
  unfold costBudget
  constructor <;> linarith

/-- **`Local` on the film**, from the cost bounds and the redraw bound of the whole window. The
window has the sticky ages A₀ to B₀, and L and δ are sticky lengths. -/
theorem local_of_costs (hn : regular (X.N ω)) (hX : RegularAxis (axis (X.N ω) (X.B ω) u))
    (hv : 0 ≤ launchSpeed X) (hAB : (B₀:ℝ) - A₀ = s) (hs : 0 < s)
    (hω : ω ∈ costsHold X W t₀ qs lam ε C k A₀ s b z) {Y : Finset ℤ}
    (ht : RedrawTest s A₀ B₀ Y (eClocks X ω) (sNoise X ω)) {I₀ I₁ : Set ℤ} (hY : I₀ ⊆ Y)
    (hI : ∀ x ∈ I₀, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * s → y ∈ I₁)
    (hz : ∀ x ∈ I₁, |(x:ℝ) - z| ≤ R₁) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hΛ : b + Real.log (2 + s) + Real.log (2 + R₁ / W (max s t₀) ^ 2) ≤ Λ)
    (hdual : ∀ q, 0 ≤ cutDual X qs lam q) (hε' : ε ≤ 1/4) {L δ er : ℝ}
    (hW : ∀ h, 0 < h → h ≤ L → 0 ≤ W (max h t₀) ∧ W (max h t₀) ≤ E₁)
    (hL : 0 < L) (hδ : 0 < δ) (cut : C * Λ ^ k ≤ δ) (err : C * E₁ * Λ ^ k ≤ X.d * er) :
    Shells.Repeat.Local (axis (X.N ω) (X.B ω) u) (filmCharge X qs lam) (launchSpeed X)
      (-(X.physical B₀ : ℝ)) (s / X.α) (L / X.α) (δ / X.α) ε er (qs * X.α) I₀ I₁ := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα := X.pos
  have hbot : (-(X.physical B₀ : ℝ)) + s / X.α = -(X.physical A₀ : ℝ) := by
    rw [clock_eq, clock_eq, Bridge.clock_coe, Bridge.clock_coe, ← hAB]; ring
  -- the error of a piece of length at most L
  have bound := fun (h : ℝ) (x y : ℤ) (hx : x ∈ I₁) =>
    budget_bound (W := W) (h := h) (y := y) hb hs.le hΛ (hz x hx)
  have pw : ∀ (h : ℝ) (x y : ℤ), x ∈ I₁ → costBudget W t₀ s b z h x y ^ k ≤ Λ ^ k :=
    fun h x y hx => pow_le_pow_left₀ (bound h x y hx).1 (bound h x y hx).2 k
  have hE : ∀ (h : ℝ) (x y : ℤ), 0 < h → h ≤ L → x ∈ I₁ →
      C * W (max h t₀) * costBudget W t₀ s b z h x y ^ k ≤ X.d * er := fun h x y h0 hl hx =>
    (mul_le_mul (mul_le_mul_of_nonneg_left (hW h h0 hl).2 hC) (pw h x y hx)
      (pow_nonneg (bound h x y hx).1 k)
      (mul_nonneg hC ((hW h h0 hl).1.trans (hW h h0 hl).2))).trans err
  have charge : ∀ (h l : ℝ) (x y : ℤ), X.α * l = h →
      X.d * filmCharge X qs lam l ((y:ℝ) - x) = h * cutDual X qs lam (((x:ℝ) - y) / h) := by
    rintro _ l x y rfl
    rw [filmCharge, mul_div_cancel₀ _ hd.ne', neg_sub]
  -- a layer of the window and its sticky age
  have age : ∀ c : Layer, IsLayer none c → Shells.before (-(X.physical B₀ : ℝ)) ≤ c →
      c ≤ Shells.before (-(X.physical B₀ : ℝ) + s / X.α) →
      ∃ T : Time, (c = pre (clock X T) ∨ c = post (clock X T)) ∧ A₀ ≤ T ∧ T ≤ B₀ := by
    intro c hc h₁ h₂
    rw [hbot] at h₂
    obtain ⟨T, g₁, g₂, g₃⟩ := layer_clock X (F := X.physical B₀) (B := X.physical A₀) hc h₁ h₂
    rw [clock_eq] at g₂ g₃
    exact ⟨T, g₁, (clock X).le_iff_le.1 g₂, (clock X).le_iff_le.1 g₃⟩
  -- the lower price of a piece of positive length
  have low : ∀ (c d : Layer) (x y : ℤ) (p : History), Shells.before (-(X.physical B₀ : ℝ)) ≤ c →
      d ≤ Shells.before (-(X.physical B₀ : ℝ) + s / X.α) → 0 < time d - time c →
      time d - time c ≤ L / X.α → Endpoints (axis (X.N ω) (X.B ω) u) none c d x y p → x ∈ I₁ →
      (1 - ε) * filmCharge X qs lam (time d - time c) ((y:ℝ) - x) - er ≤
        p.cost (launchSpeed X) := by
    intro c d x y p h1 h2 h0 hl hp hx
    have hcd : c ≤ d := by have := hp.1.1.2.2.1; rwa [hp.1.2.1, hp.1.2.2] at this
    obtain ⟨T, hT, T₁, T₂⟩ := age c (hp.1.2.1 ▸ hp.1.1.1) h1 (hcd.trans h2)
    obtain ⟨A, hA, A₁, A₂⟩ := age d (hp.1.2.2 ▸ hp.1.1.2.1) (h1.trans hcd) h2
    have len : X.α * (time d - time c) = T - A := by
      rw [time_of hT, time_of hA, Bridge.clock_coe, Bridge.clock_coe]
      field_simp
      ring
    have h3 : (0:ℝ) < T - A := len ▸ mul_pos hα h0
    have h4 : (T:ℝ) - A ≤ L := len ▸ (le_div_iff₀' hα).1 hl
    have g₁ : (A₀:ℝ) ≤ A := A₁
    have g₂ : (T:ℝ) ≤ B₀ := T₂
    obtain ⟨hb₁, V, hV⟩ := piece_on hn hp.1 hT hA
    have key := (hω A T p.start p.finish g₁ (by linarith) (by linarith)).1 _ hb₁ _ V hV
    rw [hp.2.1, hp.2.2, ← cost_path hp.1 hT hA] at key
    have h5 := hE (T - A) x y h3 h4 hx
    have h6 := charge _ (time d - time c) x y len
    refine le_of_mul_le_mul_left ?_ hd
    rw [mul_sub, mul_left_comm, h6]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro c d x y p h1 h2 hp hx
    have hcd : c ≤ d := by have := hp.1.1.2.2.1; rwa [hp.1.2.1, hp.1.2.2] at this
    obtain ⟨T, hT, T₁, T₂⟩ := age c (hp.1.2.1 ▸ hp.1.1.1) h1 (hcd.trans h2)
    obtain ⟨A, hA, A₁, A₂⟩ := age d (hp.1.2.2 ▸ hp.1.1.2.1) (h1.trans hcd) h2
    rw [hbot] at h2
    have h3 := (calm_piece X hn ht hp.1 hT hA (by rw [← clock_eq]; exact h2) T₂
      (by rw [hp.2.1]; exact hY hx)).1
    rw [hp.2.1, hp.2.2] at h3
    exact hI x hx y h3
  · intro c d x y p h1 h2 hl hp hx
    have lc : IsLayer none c := hp.1.2.1 ▸ hp.1.1.1
    have ld : IsLayer none d := hp.1.2.2 ▸ hp.1.1.2.1
    have hcd : c ≤ d := by have := hp.1.1.2.2.1; rwa [hp.1.2.1, hp.1.2.2] at this
    have t1 := Shells.Repeat.time_mono h1
    have t2 := Shells.Repeat.time_mono h2
    change -(X.physical B₀ : ℝ) ≤ time c at t1
    change time d ≤ -(X.physical B₀ : ℝ) + s / X.α at t2
    rcases (sub_nonneg.2 (Shells.Repeat.time_mono hcd)).lt_or_eq with h0 | h0
    · exact low c d x y p h1 h2 h0 hl hp hx
    -- a piece of length zero, by a short stretch of waiting
    have hS : 0 < s / X.α := div_pos hs hα
    have hL' : 0 < L / X.α := div_pos hL hα
    have z0 : filmCharge X qs lam (time d - time c) ((y:ℝ) - x) = 0 := by
      rw [← h0, filmCharge, mul_zero, zero_mul, zero_div]
    rw [z0, mul_zero, zero_sub]
    refine le_of_forall_pos_le_add fun ξ hξ => ?_
    set η := min (min (L / X.α) (s / X.α / 2)) (ξ / (launchSpeed X + 1))
    have hη : 0 < η := lt_min (lt_min hL' (half_pos hS)) (div_pos hξ (by linarith))
    have η₁ : η ≤ L / X.α := (min_le_left _ _).trans (min_le_left _ _)
    have η₂ : η ≤ s / X.α / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have η₃ : launchSpeed X * η ≤ ξ := by
      have := (le_div_iff₀ (by linarith : 0 < launchSpeed X + 1)).1 (min_le_right
        (min (L / X.α) (s / X.α / 2)) (ξ / (launchSpeed X + 1)))
      change η * (launchSpeed X + 1) ≤ ξ at this
      linarith
    have fin : ∀ b₁ b₂ : Layer, IsLayer none b₁ → IsLayer none b₂ → b₁ ≤ c → d ≤ b₂ →
        Shells.before (-(X.physical B₀ : ℝ)) ≤ b₁ →
        b₂ ≤ Shells.before (-(X.physical B₀ : ℝ) + s / X.α) →
        time b₂ - time b₁ = η → -er ≤ p.cost (launchSpeed X) + ξ := by
      intro b₁ b₂ l₁ l₂ g1 g2 g3 g4 g5
      obtain ⟨p', hp', hcost⟩ := Shells.Repeat.widen (v := launchSpeed X) hX hp l₁ l₂ g1 g2
      have k1 := low b₁ b₂ x y p' g3 g4 (g5 ▸ hη) (g5 ▸ η₁) hp' hx
      rw [g5] at k1 hcost
      rw [← h0, sub_zero] at hcost
      have k2 : 0 ≤ filmCharge X qs lam η ((y:ℝ) - x) :=
        div_nonneg (mul_nonneg (mul_nonneg hα.le hη.le) (hdual _)) hd.le
      have k3 := mul_nonneg (by linarith : 0 ≤ 1 - ε) k2
      linarith
    by_cases hr : time d + η ≤ -(X.physical B₀ : ℝ) + s / X.α
    · refine fin c (Shells.before (time d + η)) lc (.inl rfl) le_rfl
        (Prod.Lex.le_iff.2 (.inl ?_)) h1 (Shells.Repeat.before_mono hr) ?_
      · change time d < time d + η; linarith
      · change time d + η - time c = _; linarith
    · push Not at hr
      refine fin (Shells.before (time c - η)) d (.inl rfl) ld
        (Prod.Lex.le_iff.2 (.inl ?_)) le_rfl (Shells.Repeat.before_mono ?_) h2 ?_
      · change time c - η < time c; linarith
      · linarith
      · change time d - (time c - η) = _; linarith
  · intro t l x y h1 h2 h3 h4 hx hy
    have hl : 0 < l := (div_pos hδ hα).trans_le h3
    rw [hbot, clock_eq, Bridge.clock_coe] at h2
    rw [clock_eq, Bridge.clock_coe] at h1
    have hA₀ : (0:ℝ) ≤ A₀ := A₀.coe_nonneg
    obtain ⟨T, hT⟩ : ∃ T : Time, (T:ℝ) = -(X.α * t) := by
      refine ⟨⟨-(X.α * t), ?_⟩, rfl⟩
      have : t ≤ 0 := by linarith [div_nonneg hA₀ hα.le]
      linarith [mul_nonpos_of_nonneg_of_nonpos hα.le this]
    obtain ⟨A, hA⟩ : ∃ A : Time, (A:ℝ) = -(X.α * (t + l)) := by
      refine ⟨⟨-(X.α * (t + l)), ?_⟩, rfl⟩
      have : t + l ≤ 0 := by linarith [div_nonneg hA₀ hα.le]
      linarith [mul_nonpos_of_nonneg_of_nonpos hα.le this]
    have len : X.α * l = T - A := by rw [hT, hA]; ring
    have i₁ : (A₀:ℝ) ≤ A := by
      rw [hA]
      have := mul_le_mul_of_nonneg_left h2 hα.le
      rw [mul_neg, mul_div_cancel₀ _ hα.ne'] at this
      linarith
    have i₂ : (T:ℝ) ≤ A₀ + s := by
      rw [hT]
      have := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_neg, mul_div_cancel₀ _ hα.ne'] at this
      linarith
    have i₃ : (0:ℝ) < T - A := len ▸ mul_pos hα hl
    have i₄ : (T:ℝ) - A ≤ L := len ▸ (le_div_iff₀' hα).1 h4
    have i₅ : δ ≤ (T:ℝ) - A := len ▸ (div_le_iff₀' hα).1 h3
    have hy' : |(x:ℝ) - y| ≤ qs * (T - A) := by
      rw [abs_sub_comm, ← len]; linarith
    obtain ⟨q, V, hV, hq⟩ := (hω A T x y i₁ (by linarith) i₂).2 hy'
      (((mul_le_mul_of_nonneg_left (pw _ _ _ hx) hC).trans cut).trans i₅)
      (Ioc (X.physical A) (X.physical T)) Ioo_subset_Ioc_self Ioc_subset_Icc_self
    obtain ⟨z', q₁, q₂, U, U', ⟨c₁, g₁, -⟩, ⟨c₂, g₂, -⟩, rfl, -⟩ := hV
    cases g₂ with
    | step hu => exact absurd (hu.1.1.trans_eq hu.2) (lt_irrefl _)
    | stop _ =>
    have e₀ : Ioc (X.physical A) (X.physical T) ∩ Ioi (X.physical A) =
        Ioc (X.physical A) (X.physical T) := inter_eq_left.2 fun t ht => mem_Ioi.2 (mem_Ioc.1 ht).1
    have hAT : A ≤ T := NNReal.coe_le_coe.1 (by linarith)
    rw [e₀, ← window_pre] at g₁
    obtain ⟨ds, hv', -, hfin, hrew⟩ := of_route hn u (pre_layer _)
      (pre_le_pre.2 (by rw [clock_eq, clock_eq]; exact (clock X).monotone hAT)) g₁
    have l₁ : pre (X.physical T) = Shells.before t := by
      change Shells.before (-(X.physical T : ℝ)) = _
      rw [clock_eq, Bridge.clock_coe, hT, neg_div, neg_neg, mul_div_cancel_left₀ _ hα.ne']
    have l₂ : pre (X.physical A) = Shells.before (t + l) := by
      change Shells.before (-(X.physical A : ℝ)) = _
      rw [clock_eq, Bridge.clock_coe, hA, neg_div, neg_neg, mul_div_cancel_left₀ _ hα.ne']
    set p := path (pre (X.physical T)) (X.physical A) x ds
    have hp : p.Across (axis (X.N ω) (X.B ω) u) none (pre (X.physical T)) (pre (X.physical A)) :=
      ⟨hv', rfl, rfl⟩
    refine ⟨p, ⟨l₁ ▸ l₂ ▸ hp, rfl, hfin⟩, le_of_mul_le_mul_left ?_ hd⟩
    rw [cost_path hp (.inl (by rw [clock_eq])) (.inl (by rw [clock_eq])), hrew]
    have h5 := hE (T - A) x y i₃ i₄ hx
    have h6 := charge _ l x y len
    have h7 : |((x:ℝ) - y) / (T - A)| ≤ qs := by
      rwa [abs_div, abs_of_pos i₃, div_le_iff₀ i₃]
    rw [cutDual, ite_eq_left h7] at h6
    rw [add_zero] at hq
    rw [mul_add, mul_left_comm, h6]
    change pathCost X (T - A) q₁ ≤ _ at hq
    linarith

end TetrominoDeposition.Mix.Repeated
