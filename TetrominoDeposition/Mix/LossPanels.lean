/-
Le Chen. L:mix-a46, the loss, deterministic part. If every one of m panels has the shortfall
of L:mix-a9 near the centre, and the cheap paths stay near the centre, then no path is cheap.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Ring.DyadicBox.Concatenate
public import TetrominoDeposition.Ring.DyadicBox.Layers
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Ages.SuffixPersistence

public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Route good regular ring)
open Ages (Diagram)
open Ring.Confined (traceLine)

/-- Rewards add up over panels, for paths that stay in J. -/
lemma panels_add {n : Counts} {b : Cell.Bits} {τ : ℕ → Time} (hτ : Monotone τ) {J : Set ℤ}
    {d B : ℝ} (m : ℕ)
    (h : ∀ j < m, ∀ x ∈ J, ∀ (y q : ℤ) (V : Set ℤ),
      traceLine n b (τ j) (Ioc (τ j) (τ (j+1))) x y q V → d * q ≤ B)
    {x y q : ℤ} {V : Set ℤ} (hp : traceLine n b (τ 0) (Ioc (τ 0) (τ m)) x y q V) (hV : V ⊆ J) :
    d * q ≤ m * B := by
  induction m generalizing x q V with
  | zero =>
    obtain ⟨cs, hr, -⟩ := hp
    rw [Ioc_self] at hr
    cases hr with
    | stop => simp
    | step hu => exact hu.elim
  | succ m ih =>
    obtain ⟨z, r, l, U, W, hl, he, rfl, rfl⟩ :=
      Ring.Box.trace_cut (hτ (Nat.zero_le m)) (hτ m.le_succ) hp
    have h₁ := h m m.lt_succ_self x (hV (Or.inl hl.mem)) z r U hl
    have h₂ := ih (fun j hj => h j (hj.trans m.lt_succ_self)) he fun a ha => hV (Or.inr ha)
    push_cast
    linarith

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- Without a launch at the first time, a path over any of the time sets becomes a path over the
half-open interval with the same ends and sites and at least the same reward. -/
lemma piece_close {r f : ℝ} {w : Set Time} {x y q : ℤ} {V : Set ℤ} (hn : regular (X.N ω))
    (hq : ∀ i, ¬ ring (X.N ω) i (X.physical r)) (hw : Between X r f w)
    (h : pieceOn X r w x y q V ω) :
    ∃ q', q ≤ q' ∧ traceLine (X.N ω) (X.B ω) (X.physical r)
      (Ioc (X.physical r) (X.physical f)) x y q' V := by
  obtain ⟨z, a, c, U, W, hu, hl, rfl, rfl⟩ := h
  have no : ∀ u ∈ w ∩ {X.physical r}, ¬ ring (X.N ω) z u := by
    rintro u ⟨-, rfl⟩
    exact hq z
  obtain ⟨rfl, rfl, rfl⟩ := (Ring.Confined.route_empty no).1 hl
  obtain ⟨q', hq', h'⟩ := Ring.Box.close_top hn hw.1 hw.2 hu
  refine ⟨q', by simpa using hq', ?_⟩
  rwa [union_eq_self_of_subset_right (singleton_subset_iff.2 (Ring.Box.trace_terminal hu))]

/-- The shortfall bounds the reward of every path of its panel that starts near the centre. -/
lemma shortfall_panel {e s A δ η D : ℝ} {z x y q : ℤ} {V : Set ℤ} (hn : good (X.N ω))
    (he : 0 ≤ e) (hs : 0 ≤ s) (hA : 0 ≤ A) (hη : 0 ≤ η) (h : ω ∈ shortfallOn X e s A δ η D z)
    (hx : |(x:ℝ) - z| ≤ D * A ^ 2)
    (hp : traceLine (X.N ω) (X.B ω) (X.physical e)
      (Ioc (X.physical e) (X.physical (e + s))) x y q V) :
    X.d * q ≤ X.drift * s + s * X.speed 0 - δ * A := by
  obtain ⟨cs, hr, -⟩ := hp
  have hle : X.physical e ≤ X.physical (e + s) := X.physical_mono (by linarith)
  have hmem : q ∈ Cell.weightsAt (X.N ω) (Cell.marks (X.B ω)) (X.physical e)
    (X.physical (e + s)) y x := ⟨cs, hr⟩
  have hbot : Cell.passage (X.N ω) (Cell.marks (X.B ω)) (X.physical e) (X.physical (e + s)) y x ≠
      ⊥ := fun hb => by simp [Cell.passage_bot.1 hb] at hmem
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hq : q ≤ k := ((Cell.passage_coe hn hle).1 hk.symm).2 hmem
  have hscore : X.HasScore e s 0 y x ω (X.d * k - X.drift * s + 0 * ((y:ℝ) - x)) := by
    refine ⟨k, ?_, rfl⟩
    rw [X.slab_start, X.slab_finish he hs]
    exact hk.symm
  have hb := h y x _ hx hscore
  have hpen : 0 ≤ η * |(y:ℝ) - x| / A := by positivity
  have hd : X.d * q ≤ X.d * k :=
    mul_le_mul_of_nonneg_left (Int.cast_le.2 hq) (Real.sqrt_nonneg _)
  linarith

/-- The loss from m panels. The cheap paths from U are assumed to stay near the centre. -/
theorem loss_panels {e s A δ η D K : ℝ} {z : ℤ} {U : Set ℤ} {m : ℕ} (hn : good (X.N ω))
    (hq : ∀ i, ¬ ring (X.N ω) i (X.physical e)) (he : 0 ≤ e) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hη : 0 ≤ η) (h : ∀ j < m, ω ∈ shortfallOn X (e + j * s) s A δ η D z)
    (hstay : ∀ w, Between X e (e + m * s) w → ∀ x ∈ U, ∀ (y q : ℤ) (V : Set ℤ),
      pieceOn X e w x y q V ω → pathCost X (m * s) q ≤ K → V ⊆ sitesNear z (D * A ^ 2))
    (hK : K < m * (δ * A)) : ω ∈ lossOn X e (e + m * s) U K := by
  intro w hw x hx y q V hp
  rw [add_sub_cancel_left]
  by_contra hc
  have hV := hstay w hw x hx y q V hp (not_lt.1 hc)
  obtain ⟨q', hqq, hp'⟩ := piece_close X hn.1 hq hw hp
  let τ : ℕ → Time := fun j => X.physical (e + j * s)
  have hτ : Monotone τ := fun i j hij => X.physical_mono (by
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    nlinarith)
  have h0 : τ 0 = X.physical e := by simp [τ]
  have hall := panels_add (d := X.d) (B := X.drift * s + s * X.speed 0 - δ * A) hτ m
    (fun j hj a ha c r W hr => shortfall_panel X hn (by positivity) hs hA hη (h j hj) ha (by
      have e₁ : e + j * s + s = e + ((j + 1 : ℕ) : ℝ) * s := by push_cast; ring
      rw [e₁]
      exact hr)) (by rw [h0]; exact hp') hV
  have hd : X.d * q ≤ X.d * q' :=
    mul_le_mul_of_nonneg_left (Int.cast_le.2 hqq) (Real.sqrt_nonneg _)
  simp only [pathCost] at hc
  nlinarith

end OneDiagram

end TetrominoDeposition.Mix
