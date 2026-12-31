/-
Le Chen. L:mix-shell, the test sets of L:mix-cost. A field whose crop passes the test of a
shell has the bounds of E:mix-53 for its own paths in that shell, on either side of time zero.
These test sets give the variables U_I. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Family
public import TetrominoDeposition.Mix.Shell.Negative
import TetrominoDeposition.Graphical.Depth
import TetrominoDeposition.Shells.CuttingPlanarity.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Marks Time good)
open Cell (RecordZ AxisZ stored storeField fieldOf)
open Shells (History Layer Endpoints Launch RegularAxis Cutting IsLayer time)
open Shells.Dual (phi values)
open Shells.Variables (Band side span inner outer left right radius precision precision_ge
  radius_pos outer_eq)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- **The dictionary of a shell.** Layers in the shell are cut ages of the slab that faces it. -/
theorem facing_shows {I : Band} {Y : AxisZ} (hq : ∀ b, Quiet X (side b Y)) (hr : RegularAxis Y)
    {c : ClockSpace.{v}} (hn : good c.down.1.1)
    (e : stored (onClocks X).N (onClocks X).B c = facing X I Y) {a b : Layer}
    (ha : IsLayer none a) (hb : IsLayer none b) (hi : InShell X I a b) :
    ∃ (r f : ℝ) (w : Set Time), slabStart I ≤ r ∧ r < f ∧ f ≤ slabStart I + span I ∧
      f - r = ageBetween X a b ∧ Between (onClocks X) r f w ∧
      Shows c.down.1.1 c.down.1.2 Y a b (X.physical r) w := by
  have hα := X.pos
  obtain ⟨h1, h2, h3⟩ := hi
  have layer {d : Layer} (h : IsLayer none d) :
      d = Shells.before (time d) ∨ d = Shells.after (time d) := by
    rcases h with h | h | ⟨h, -⟩
    exacts [.inl h, .inr h, absurd rfl h]
  have hlt : X.α * time a < X.α * time b := mul_lt_mul_of_pos_left h3 hα
  have e' : storeField (fieldOf c.down.1.1 c.down.1.2) = facing X I Y := e
  obtain ⟨i, k⟩ := I
  cases i with
  | false =>
    have l1 : -outer (false, k) ≤ X.α * time a := h1
    have l2 : X.α * time b ≤ -inner (false, k) := h2
    have i0 := inner_nonneg (false, k)
    have back {t : ℝ} (ht : X.α * t ≤ 0) : -((X.physical (-(X.α * t)) : ℝ≥0) : ℝ) = t := by
      unfold Diagram.physical
      rw [Real.coe_toNNReal _ (div_nonneg (neg_nonneg.2 ht) hα.le)]
      field_simp
    have ba := back (by linarith : X.α * time a ≤ 0)
    have bb := back (by linarith : X.α * time b ≤ 0)
    refine ⟨-(X.α * time b), -(X.α * time a), ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := negative_side (s := X.physical (-(X.α * time b)))
      (t := X.physical (-(X.α * time a))) (a := a) (c := b) hr (Shells.cuttingPlanarity Y hr).1 hn
      e'.symm (by rw [← NNReal.coe_lt_coe]; linarith)
      (fun _ z => by simpa using clear_time X hq (t := 0) (.inl rfl) z)
      (by rw [ba]; exact layer ha) (by rw [bb]; exact layer hb)
    refine ⟨w, ?_, by linarith, ?_, ?_, ⟨w1, w2⟩, w3⟩
    · change inner (false, k) ≤ _
      linarith
    · change _ ≤ inner (false, k) + span (false, k)
      change -(inner (false, k) + span (false, k)) ≤ _ at l1
      linarith
    · unfold ageBetween
      ring
  | true =>
    have l1 : inner (true, k) ≤ X.α * time a := h1
    have l2 : X.α * time b ≤ outer (true, k) := h2
    have o0 : 0 < outer (true, k) := by rw [outer_eq]; exact radius_pos _
    have eT : ((X.physical (outer (true, k)) : ℝ≥0) : ℝ) = outer (true, k) / X.α :=
      Real.coe_toNNReal _ (div_nonneg o0.le hα.le)
    have shift (t : ℝ) : (X.physical (outer (true, k)) - t).toNNReal =
        X.physical (outer (true, k) - X.α * t) := by
      rw [eT]
      unfold Diagram.physical
      congr 1
      field_simp
    refine ⟨outer (true, k) - X.α * time b, outer (true, k) - X.α * time a, ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := positive_side (a := a) (c := b) (s := time a) (t := time b)
      (turnAxis_turned.{v} (X.physical (outer (true, k))) hr) hn e'.symm h3
      (by rw [eT, le_div_iff₀ hα]; linarith)
      (fun z => by
        rw [eT]
        exact clear_time X hq (.inr ⟨k, by rw [outer_eq, abs_of_pos (radius_pos _)]⟩) z)
      (layer ha) (layer hb)
    rw [shift, shift] at w1 w2
    rw [shift] at w3
    refine ⟨w, ?_, by linarith, ?_, ?_, ⟨w1, w2⟩, w3⟩
    · change (0:ℝ) ≤ _
      linarith
    · change _ ≤ (0:ℝ) + span (true, k)
      change _ ≤ inner (true, k) + span (true, k) at l2
      have : outer (true, k) = inner (true, k) + span (true, k) := rfl
      linarith
    · unfold ageBetween
      ring

/-- E:mix-53 for the ordinary paths of the field Y in the shell I, with the budget u at zero. -/
structure ShellCosts (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) (I : Band) (u : ℝ) (Y : AxisZ) :
    Prop where
  lower : ∀ l : History, l.Valid Y none → InShell X I l.first l.last →
    let h := ageBetween X l.first l.last
    (1 - ε) * (h * cutDual X qs lam (((l.start:ℝ) - l.finish) / h)) -
      C * A (max h t₀) * costBudget A t₀ (span I) u 0 h l.start l.finish ^ p ≤ historyCost X l
  upper : ∀ a b, IsLayer none a → IsLayer none b → InShell X I a b → ∀ x y : ℤ,
    let h := ageBetween X a b
    let V := costBudget A t₀ (span I) u 0 h x y
    |(x:ℝ) - y| ≤ qs * h → C * V ^ p ≤ h → ∃ l, Endpoints Y none a b x y l ∧
      historyCost X l ≤ (1 + ε) * (h * phi X.speed (((x:ℝ) - y) / h)) + C * A (max h t₀) * V ^ p

variable {X} in
theorem shell_costs {A : ℝ → ℝ} {t₀ qs lam ε C u : ℝ} {p : ℕ} {I : Band} {Y : AxisZ}
    (hq : ∀ b, Quiet X (side b Y)) (hr : RegularAxis Y) {c : ClockSpace.{v}}
    (hn : good c.down.1.1)
    (hc : c ∈ costsHold (onClocks X) A t₀ qs lam ε C p (slabStart I) (span I) u 0)
    (e : stored (onClocks X).N (onClocks X).B c = facing X I Y) :
    ShellCosts X A t₀ qs lam ε C p I u Y := by
  have es := onClocks_speed X
  have ec (h : ℝ) (q : ℤ) : pathCost (onClocks X) h q = pathCost X h q := by
    unfold pathCost
    rw [es]
    rfl
  have ed (q : ℝ) : cutDual (onClocks X) qs lam q = cutDual X qs lam q := by
    unfold cutDual
    rw [es]
  constructor
  · intro l hl hi
    obtain ⟨r, f, w, h1, h2, h3, h4, h5, h6⟩ := facing_shows X hq hr hn e hl.1 hl.2.1 hi
    obtain ⟨V, hV⟩ := (h6 l.start l.finish l.reward).1 ⟨l, ⟨⟨hl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩
    have k := (hc r f l.start l.finish h1 h2 h3).1 w h5 l.reward V hV
    rw [ec, h4, ed] at k
    exact k
  · intro a b ha hb hi x y h V h7 h8
    obtain ⟨r, f, w, h1, h2, h3, h4, h5, h6⟩ := facing_shows X hq hr hn e ha hb hi
    have k := (hc r f x y h1 h2 h3).2
    rw [h4] at k
    obtain ⟨q, W, h9, h10⟩ := k h7 h8 w h5.1 h5.2
    obtain ⟨l, hl, rfl⟩ := (h6 x y q).2 ⟨W, h9⟩
    refine ⟨l, hl, ?_⟩
    have h11 : pathCost (onClocks X) (f - r) l.reward ≤ _ := h10
    rw [ec, h4, es] at h11
    obtain ⟨⟨-, rfl, rfl⟩, -⟩ := hl
    exact h11

/-- **The test family of L:mix-cost and the variables it gives.** From the first age t₀ on, for each
accuracy and cutoff age, almost surely every assigned field that passes the test of I, n, k has the
bounds of E:mix-53 in I with the budget `precision n k`. -/
theorem cost_readers (H : UniformCosts.{v}) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ (p : ℕ) (r₀ : ℝ), 1 ≤ p ∧ t₀ ≤ r₀ ∧
      ∀ rs : ℝ, r₀ ≤ rs → ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
        (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
          let qs := A rs ^ 2 / rs
          (∃ lam, Supports X qs lam) ∧ ∀ lam : ℝ, Supports X qs lam → ∀ D : ℝ,
            ∃ E : Band → ℕ → ℕ → Set RecordZ, Tests X C E ∧
              ShellReaders X A t₀ D (2 * C * Real.exp 1) (reader A t₀ D E) ∧
              ∀ᵐ w ∂fourLaw X, ∀ L i I n k, ageHalf X I (assigned X A t₀ D L i w) ∈ E I n k →
                ShellCosts X A t₀ qs lam ε C p I (precision n k) (assigned X A t₀ D L i w) := by
  obtain ⟨t₀, ht, H⟩ := H
  refine ⟨t₀, ht, fun ε h1 h2 => ?_⟩
  obtain ⟨p, r₀, hp, hr, H⟩ := H ε h1 h2
  refine ⟨p, r₀, hp, hr, fun rs hs => ?_⟩
  obtain ⟨C, hC, H⟩ := H rs hs
  refine ⟨C, hC, fun S _ X => ⟨(H S X).1, fun A hA => ?_⟩⟩
  intro qs
  refine ⟨((H S X).2 A hA).2.1, fun lam hl D => ?_⟩
  have es := onClocks_speed X
  have hA' : ScaleFrom (onClocks X) t₀ A := fun s h => by
    have k := hA s h
    unfold IsScale at k ⊢
    rwa [es]
  have hl' : lam * qs - ((onClocks X).speed lam - (onClocks X).speed 0) =
      phi (onClocks X).speed qs := by
    rw [es]
    exact hl
  have key := ((H ClockSpace.{v} (onClocks X)).2 A hA').2.2 lam hl'
  have one (I : Band) : 1 ≤ span I := one_le_pow₀ one_le_two
  have hg : ∀ᵐ c ∂(onClocks X).law, good ((onClocks X).N c) :=
    (Graphical.depth_and_good (onClocks X).clocks.1).2
  obtain ⟨E, hE, hw⟩ := tests_of X A t₀ D hC
    (fun I n k => {c | good c.down.1.1 ∧ c ∈ costsHold (onClocks X) A t₀ qs lam ε C p
      (slabStart I) (span I) (precision n k) 0}) fun I n k => by
    obtain ⟨G, mG, h3, h4⟩ := key (slabStart I) (span I) (precision n k) 0 (slabStart_nonneg I)
      (one I) (precision_ge n k)
    refine ⟨G, mG, ?_, h4⟩
    filter_upwards [h3, hg] with c h5 h6 h7
    exact ⟨h6, h5 h7⟩
  refine ⟨E, hE, readers_of A t₀ D hE, ?_⟩
  filter_upwards [hw, sound_ae X A t₀ D] with w h5 h6 L i I n k h7
  obtain ⟨c, ⟨h8, h9⟩, h10⟩ := h5 L i I n k h7
  exact shell_costs (h6 L i) (h6.axis X L i).1 h8 h9 h10

end TetrominoDeposition.Mix.Shell
