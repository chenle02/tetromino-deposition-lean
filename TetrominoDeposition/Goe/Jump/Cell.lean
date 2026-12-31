/-
Le Chen. The two tests as a function of the profile X seen by the reverse test and of the
profile Y seen by the forward test, and its second difference for profiles that change on one
cell. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Pairing
public import TetrominoDeposition.Goe.Jump.HybridLaw
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- The maximum of A + U on E, written so that it moves with A under every shift. -/
def top (E : Set ℚ) (U A : Path) : ℝ := act E 0 (fun q _ => U q) A 0

lemma top_shift (E : Set ℚ) (U A : Path) (c : ℝ) :
    top E U (fun q => A q + c) = top E U A + c := congrFun (act_shift E 0 _ A c) 0

lemma top_congr {E : Set ℚ} (h0 : 0 ∈ E) (U : Path) {A A' : Path} (h : ∀ q ∈ E, A q = A' q) :
    top E U A = top E U A' := congrFun (act_congr h0 _ h) 0

lemma top_comp {α : Type*} [MeasurableSpace α] {U A : α → Path} (hU : Measurable U)
    (hA : Measurable A) (E : Set ℚ) : Measurable fun a => top E (U a) (A a) := by
  have h : Measurable fun a => ((fun q _ => U a q : Ker)) := measurable_pi_iff.2 fun q =>
    measurable_pi_iff.2 fun _ => (measurable_pi_apply q).comp hU
  exact (measurable_pi_apply 0).comp (act_comp h hA E 0)

lemma top_peak {E : Set ℚ} (h0 : 0 ∈ E) {U A : Path}
    (bd : BddAbove (range fun q : E => A q + U q)) : top E U A = peak E U A := by
  have : Nonempty E := ⟨⟨0, h0⟩⟩
  have e : (fun q : E => A q - A 0 + U q) = fun q : E => (A q + U q) + -A 0 := by ext q; ring
  have m := (OrderIso.addRight (-A 0)).map_ciSup bd
  simp only [top, act, e]
  have m' : (⨆ q : E, (A q + U q) + -A 0) = (⨆ q : E, A q + U q) + -A 0 := m.symm
  rw [m', peak]
  ring

lemma pairing_meas {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hψ : Continuous ψ)
    (hφ : Continuous φ) : Measurable fun p : ℝ × (Fin m → ℝ) => pairing ψ φ p.1 p.2 := by
  have h : Continuous fun z : (ℝ × (Fin m → ℝ)) × ℝ =>
      φ (fun i => z.2 + z.1.2 i) * ψ (z.2 + z.1.1) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

section Duo

variable (ψ : ℝ → ℝ) {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (E E' : Set ℚ)

/-- The product of the tests for the profiles X and Y. -/
def duo (U : Path) (V : Fin m → Path) (X Y : Path) : ℝ :=
  pairing ψ φ (top E U Y) fun i => -top E' (V i) fun q => -X q

lemma duo_shift (U : Path) (V : Fin m → Path) (X Y : Path) (c : ℝ) :
    duo ψ φ E E' U V (fun q => X q + c) (fun q => Y q + c) = duo ψ φ E E' U V X Y := by
  have e (i : Fin m) : -top E' (V i) (fun q => -(X q + c)) = -top E' (V i) (fun q => -X q) + c := by
    have := top_shift E' (V i) (fun q => -X q) (-c)
    rw [show (fun q => -(X q + c)) = fun q => -X q + -c by ext q; ring, this]
    ring
  simp only [duo, e, top_shift, pairing_shift]

lemma duo_drop (U : Path) (V : Fin m → Path) (X Y : Path) (c : ℝ) :
    duo ψ φ E E' U V (drop X c) (drop Y c) = duo ψ φ E E' U V X Y := by
  have := duo_shift ψ φ E E' U V X Y (-c)
  simp only [← sub_eq_add_neg] at this
  exact this

variable {ψ φ E E'}

lemma duo_congr (h0 : 0 ∈ E) (h0' : 0 ∈ E') (U : Path) (V : Fin m → Path) {X X' Y Y' : Path}
    (hX : ∀ q ∈ E', X q = X' q) (hY : ∀ q ∈ E, Y q = Y' q) :
    duo ψ φ E E' U V X Y = duo ψ φ E E' U V X' Y' := by
  rw [duo, duo, top_congr h0 U hY]
  congr 1
  ext i
  rw [top_congr h0' (V i) fun q hq => by rw [hX q hq]]

lemma duo_comp (hψ : Continuous ψ) (hφ : Continuous φ) {α : Type*} [MeasurableSpace α]
    {U : α → Path} {V : α → Fin m → Path} {X Y : α → Path} (hU : Measurable U)
    (hV : ∀ i, Measurable fun a => V a i) (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun a => duo ψ φ E E' (U a) (V a) (X a) (Y a) :=
  (pairing_meas hψ hφ).comp ((top_comp hU hY E).prodMk (measurable_pi_iff.2 fun i =>
    (top_comp (hV i) (neg_meas.comp hX) E').neg))

/-- The constant of the two tests. -/
structure Tests (ψ : ℝ → ℝ) (φ : (Fin m → ℝ) → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  cψ : Continuous ψ
  cφ : Continuous φ
  bound : ∀ (a : ℝ) (v : Fin m → ℝ), |pairing ψ φ a v| ≤ C
  second : ∀ (a a' : ℝ) (v v' : Fin m → ℝ) (δ : ℝ), (∀ i, |v i - v' i| ≤ δ) → 0 ≤ δ →
    |pairing ψ φ a v - pairing ψ φ a' v - (pairing ψ φ a v' - pairing ψ φ a' v')| ≤
      C * |a - a'| * δ

/-- The second difference of the tests. -/
def crossed (ψ : ℝ → ℝ) (φ : (Fin m → ℝ) → ℝ) (E E' : Set ℚ) (U : Path) (V : Fin m → Path)
    (X X' Y Y' : Path) : ℝ :=
  duo ψ φ E E' U V X Y - duo ψ φ E E' U V X' Y -
    (duo ψ φ E E' U V X Y' - duo ψ φ E E' U V X' Y')

variable {C : ℝ}

lemma crossed_bound (T : Tests ψ φ C) (U : Path) (V : Fin m → Path) (X X' Y Y' : Path) :
    |crossed ψ φ E E' U V X X' Y Y'| ≤ 4 * C := by
  have h (X Y : Path) := abs_le.1 (T.bound (top E U Y) fun i => -top E' (V i) fun q => -X q)
  simp only [crossed, duo]
  exact abs_le.2 ⟨by linarith [(h X Y).1, (h X' Y).2, (h X Y').2, (h X' Y').1],
    by linarith [(h X Y).2, (h X' Y).1, (h X Y').1, (h X' Y').2]⟩

/-- A cell that the forward test does not see. -/
lemma crossed_unseen (h0 : 0 ∈ E) (U : Path) (V : Fin m → Path) (X X' : Path) {Y Y' : Path}
    (h : ∀ q ∈ E, Y q = Y' q) : crossed ψ φ E E' U V X X' Y Y' = 0 := by
  simp only [crossed, duo, top_congr h0 U h]
  ring

/-- The profile nearly reaches its maximum over E at x. -/
def nearQ (E : Set ℚ) (U : Path) (Δ : ℝ) (x : ℚ) : Set Path :=
  {H | ∀ y ∈ E, H y + U y ≤ H x + U x + 4 * Δ}

lemma nearQ_meas (E : Set ℚ) (U : Path) (Δ : ℝ) (x : ℚ) : MeasurableSet (nearQ E U Δ x) := by
  have : nearQ E U Δ x = ⋂ y ∈ E, {H : Path | H y + U y ≤ H x + U x + 4 * Δ} := by
    ext H; simp [nearQ]
  rw [this]
  exact .biInter (to_countable _) fun y _ => measurableSet_le
    ((measurable_pi_apply y).add_const _) (((measurable_pi_apply x).add_const _).add_const _)

/-- Both tests nearly reach their extreme values in the cell. -/
def both (E E' : Set ℚ) (U V : Path) (Δ : ℝ) (x y : ℚ) : Set Path :=
  {G | G ∈ nearQ E U Δ x ∧ (fun q => -G q) ∈ nearQ E' V Δ y}

lemma both_meas (E E' : Set ℚ) (U V : Path) (Δ : ℝ) (x y : ℚ) :
    MeasurableSet (both E E' U V Δ x y) :=
  (nearQ_meas E U Δ x).inter (neg_meas (nearQ_meas E' V Δ y))

/-- **One cell.** -/
theorem crossed_cell (T : Tests ψ φ C) (h0 : 0 ∈ E) (sub : E ⊆ E') {D : Set ℚ} {U : Path}
    {V : Fin m → Path} {G X X' Y Y' : Path} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (bU : BddAbove ((fun q => G q + U q) '' E)) (bV : ∀ i, BddAbove ((fun q => -G q + V i q) '' E'))
    (cX : ∀ q ∈ E', |X q - G q| ≤ Δ) (cX' : ∀ q ∈ E', |X' q - G q| ≤ Δ)
    (cY : ∀ q ∈ E, |Y q - G q| ≤ Δ) (cY' : ∀ q ∈ E, |Y' q - G q| ≤ Δ)
    (oX : ∀ q ∈ E', q ∉ D → X q = X' q) (oY : ∀ q ∈ E, q ∉ D → Y q = Y' q)
    (osc : ∀ q ∈ E' ∩ D, ∀ r ∈ E' ∩ D, |G q - G r| ≤ Δ) {x : ℚ} {y : Fin m → ℚ}
    (hx : x ∈ E ∩ D ∧ ∀ q ∈ E ∩ D, U q ≤ U x + Δ)
    (hy : ∀ i, y i ∈ E' ∩ D ∧ ∀ q ∈ E' ∩ D, V i q ≤ V i (y i) + Δ) :
    |crossed ψ φ E E' U V X X' Y Y'| ≤
      4 * C * Δ ^ 2 * ∑ i, (both E E' U (V i) Δ x (y i)).indicator 1 G := by
  have C0 := T.pos
  have bdd {F : Set ℚ} {W A H : Path} (b : BddAbove ((fun q => H q + W q) '' F))
      (h : ∀ q ∈ F, |A q - H q| ≤ Δ) : BddAbove (range fun q : F => A q + W q) := by
    obtain ⟨c, hc⟩ := b
    refine ⟨c + Δ, ?_⟩
    rintro _ ⟨q, rfl⟩
    have h1 := hc (mem_image_of_mem _ q.2)
    have h2 := (abs_le.1 (h q q.2)).2
    dsimp only at h1 ⊢
    linarith
  have neg {A : Path} (h : ∀ q ∈ E', |A q - G q| ≤ Δ) : ∀ q ∈ E', |-A q - -G q| ≤ Δ := by
    intro q hq
    rw [neg_sub_neg, abs_sub_comm]
    exact h q hq
  have pY := peak_cell (D := D) ⟨0, h0⟩ bU cY cY' oY
  have pX (i) := peak_cell (D := D) (H := fun q => -G q) (A := fun q => -X q)
    (A' := fun q => -X' q) ⟨0, sub h0⟩ (bV i) (neg cX) (neg cX')
    fun q hq hD => by rw [oX q hq hD]
  have eY := top_peak h0 (bdd bU cY)
  have eY' := top_peak h0 (bdd bU cY')
  have eX (i) := top_peak (U := V i) (A := fun q => -X q) (sub h0)
    (bdd (H := fun q => -G q) (A := fun q => -X q) (bV i) (neg cX))
  have eX' (i) := top_peak (U := V i) (A := fun q => -X' q) (sub h0)
    (bdd (H := fun q => -G q) (A := fun q => -X' q) (bV i) (neg cX'))
  set s := ∑ i, (both E E' U (V i) Δ x (y i)).indicator (1 : Path → ℝ) G
  have s0 : 0 ≤ s := Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have e : crossed ψ φ E E' U V X X' Y Y' =
      pairing ψ φ (peak E U Y) (fun i => -peak E' (V i) fun q => -X q) -
        pairing ψ φ (peak E U Y') (fun i => -peak E' (V i) fun q => -X q) -
        (pairing ψ φ (peak E U Y) (fun i => -peak E' (V i) fun q => -X' q) -
          pairing ψ φ (peak E U Y') (fun i => -peak E' (V i) fun q => -X' q)) := by
    simp only [crossed, duo, eY, eY', eX, eX']
    ring
  rw [e]
  by_cases h1 : peak E U Y = peak E U Y'
  · rw [h1, sub_self, sub_self, sub_self, abs_zero]
    positivity
  by_cases h2 : ∃ i, peak E' (V i) (fun q => -X q) ≠ peak E' (V i) fun q => -X' q
  · obtain ⟨i, hi⟩ := h2
    have near1 : G ∈ nearQ E U Δ x := fun q hq => by
      have := pY.2 h1 (G x + U x + 2 * Δ) (fun r hr => by
        have a1 := (abs_le.1 (osc r ⟨sub hr.1, hr.2⟩ x ⟨sub hx.1.1, hx.1.2⟩)).2
        have a2 := hx.2 r hr
        linarith) q hq
      linarith
    have near2 : (fun q => -G q) ∈ nearQ E' (V i) Δ (y i) := fun q hq => by
      have := (pX i).2 hi (-G (y i) + V i (y i) + 2 * Δ) (fun r hr => by
        have a1 := (abs_le.1 (osc r hr (y i) (hy i).1)).1
        have a2 := (hy i).2 r hr
        linarith) q hq
      dsimp only at this ⊢
      linarith
    have s1 : 1 ≤ s := by
      have h := Finset.single_le_sum (f := fun i =>
        (both E E' U (V i) Δ x (y i)).indicator (1 : Path → ℝ) G)
        (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i)
      have m : G ∈ both E E' U (V i) Δ x (y i) := ⟨near1, near2⟩
      simpa only [indicator_of_mem m, Pi.one_apply] using h
    have b := T.second (peak E U Y) (peak E U Y') (fun i => -peak E' (V i) fun q => -X q)
      (fun i => -peak E' (V i) fun q => -X' q) (2 * Δ) (fun i => by
        rw [neg_sub_neg, abs_sub_comm]
        exact (pX i).1) (by linarith)
    refine b.trans ?_
    calc C * |peak E U Y - peak E U Y'| * (2 * Δ) ≤ C * (2 * Δ) * (2 * Δ) := by
          gcongr
          exact pY.1
      _ = 4 * C * Δ ^ 2 * 1 := by ring
      _ ≤ 4 * C * Δ ^ 2 * s := by gcongr
  · push Not at h2
    simp only [h2, sub_self, abs_zero]
    positivity

end Duo

end TetrominoDeposition.Goe.Jump
