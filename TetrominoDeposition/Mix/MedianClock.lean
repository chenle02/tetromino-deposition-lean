/-
Le Chen. The tests of L:power-range-tests and L:power-prescribed, read on the clocks of the
model space. The library's lemmas on couplings and translations then apply without change.
Book, L:power-resample and L:power-translate.
-/
module

public import TetrominoDeposition.Mix.MedianEnergy
public import TetrominoDeposition.Mix.SpeedFresh
public import TetrominoDeposition.Cell.ResampleAndTranslateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

section Gear

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The velocity of the clocks, written with the sticky speed. -/
abbrev gear : ℝ → ℝ := Units.back X.d (X.α * X.drift) fun w => X.α * X.speed w

lemma gear_mul {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (X.physical s : ℝ) * gear X (u / X.d) = (s * X.speed u + X.drift * s) / X.d := by
  have hd := (unit_pos X).ne'
  have ha : (X.α : ℝ) ≠ 0 := X.pos.ne'
  rw [physical_cast X hs]
  simp only [gear, Units.back, mul_div_cancel₀ _ hd]
  field_simp

lemma gear_cont : Continuous fun w => X.α * X.speed w :=
  continuous_const.mul (continuousOn_univ.mp ((sticky_speed X).1.continuousOn isOpen_univ))

lemma gear_loss {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (x u : ℝ) :
    tiltLoss (gear X) (a / X.d) (X.physical s) x (u / X.d) = tiltLoss X.speed a s x u / X.d := by
  have hp : (X.α : ℝ) ≠ 0 := X.pos.ne'
  have ho : objective (fun w => X.α * X.speed w) (X.physical s) x = objective X.speed s x := by
    funext w
    simp only [objective, physical_cast X hs]
    field_simp
  rw [Units.loss_units (unit_pos X) (gear_cont X) ha]
  simp only [tiltLoss, bestValue, ho]

lemma gear_best {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (x : ℝ) :
    bestValue (gear X) (a / X.d) (X.physical s) x =
      (bestValue X.speed a s x + X.drift * s) / X.d := by
  have h := gear_loss X ha hs x 0
  have h2 := gear_mul X hs 0
  simp only [tiltLoss, objective, zero_div, zero_mul, sub_zero] at h h2
  rw [h2] at h
  have : (bestValue X.speed a s x + X.drift * s) / X.d =
      (s * X.speed 0 + X.drift * s) / X.d - (s * X.speed 0 - bestValue X.speed a s x) / X.d := by
    ring
  linarith

end Gear

section Film

variable {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags)
include hN hB

lemma joined_links {a s e : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (x y : ℤ) :
    ∀ᵐ f ∂X.law, f ∉ unjoined X 0 s x y (bestValue X.speed a s ((x:ℝ)-y) - 54*e) →
      links f (X.physical s) (gear X) (a / X.d) (e / X.d) x y := by
  have hd := unit_pos X
  filter_upwards [film_ready (film_clocks hN hB)] with f hf hj
  obtain ⟨p,⟨k,hk,rfl⟩,hb⟩ := not_not.mp hj
  have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
  rw [Diagram.slab_start, Diagram.slab_finish X le_rfl hs, h0, zero_add, hN, hB,
    marks_flags] at hk
  refine ⟨k,((passage_coe hf.1 bot_le).1 hk).1,?_⟩
  rw [gear_best X ha hs, ← mul_div_assoc, ← sub_div, div_le_iff₀ hd]
  linarith

lemma joins_uniform {a s u E e Y : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (h : ∀ x y : ℤ, tiltLoss X.speed a s ((x:ℝ)-y) u ≤ E →
      X.law.real (unjoined X 0 s x y (bestValue X.speed a s ((x:ℝ)-y) - 54*e)) ≤ Y) :
    uniformLinks X.law (X.physical s) (gear X) (a / X.d) (u / X.d) (E / X.d) (e / X.d) Y := by
  intro x y hl
  rw [gear_loss X ha hs, div_le_div_iff_of_pos_right (unit_pos X)] at hl
  refine le_trans (real_event_le ?_) (h x y hl)
  filter_upwards [joined_links hN hB (e := e) ha hs x y] with f hf hl
  by_contra hn
  exact hl (hf hn)

variable {a u T R C A Y : ℝ} {Z W : ℝ → ℝ}

omit hN hB in
lemma clock_window (hT : 0 ≤ T) {t : Time}
    (ht : (t:ℝ) ∈ Icc ((X.physical T:ℝ)/R) (2*(X.physical T:ℝ))) :
    X.α * (t:ℝ) ∈ Icc (T/R) (2*T) := by
  have hp : (0:ℝ) < X.α := X.pos
  have h1 := mul_le_mul_of_nonneg_left ht.1 hp.le
  have h2 := mul_le_mul_of_nonneg_left ht.2 hp.le
  rw [← mul_div_assoc, back_physical X hT] at h1
  rw [mul_left_comm, back_physical X hT] at h2
  exact ⟨h1,h2⟩

lemma film_bands (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc (T/R) (2*T), ∀ x : ℝ,
      X.law.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc x (x + R^8 * W T) ∧
        s * X.speed u + C*A*Z s < X.score 0 s u z ω} ≤ Y) :
    bandsHold X.law (X.physical T) (gear X) (u / X.d) R (W T) C A Y
      (fun t => Z (X.α * t) / X.d) := by
  intro t ht x
  have hd := unit_pos X
  have hs := mul_nonneg X.pos.le t.coe_nonneg
  refine le_trans (le_of_eq ?_) (h _ (clock_window hT ht) x)
  congr 1
  ext f
  refine exists_congr fun z => and_congr_right fun _ => ?_
  have hw : X.slab 0 (X.α * t) = spanWindow 0 t := by
    rw [Diagram.slab, move_initial, physical_back]
    simp [Diagram.physical]
  have hg := gear_mul X hs u
  rw [physical_back] at hg
  rw [Diagram.score, hw, hN, hB, hg, ← mul_div_assoc, ← add_div, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

lemma film_grids (ha : 0 ≤ a) (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc (T/R) (2*T), ∀ ν : ℝ, (∀ w, X.speed u + ν * (w - u) ≤ X.speed w) →
      ∀ j : ℕ, 0 < j → (j:ℝ) * s ∈ Icc T (2*T) →
        ∃ F : Set Film, MeasurableSet F ∧ X.law.real F ≤ Y ∧
          ∀ ω ∉ F, Ranged X a u ν C A R (Z s) (W s) (W T) s j ω) :
    gridsHold X.law (X.physical T) (gear X) (a / X.d) (u / X.d) R C A Y
      (fun t => Z (X.α * t) / X.d) (fun t => W (X.α * t)) := by
  intro t ht j hj hj'
  have hp : (0:ℝ) < X.α := X.pos
  have hjs : (j:ℝ) * (X.α * t) ∈ Icc T (2*T) := by
    have e : ((gridTime t j : Time) : ℝ) = j * t := by simp [gridTime]
    rw [e] at hj'
    have h1 := mul_le_mul_of_nonneg_left hj'.1 hp.le
    have h2 := mul_le_mul_of_nonneg_left hj'.2 hp.le
    rw [back_physical X hT] at h1
    rw [mul_left_comm (X.α:ℝ) 2, back_physical X hT] at h2
    rw [mul_left_comm]
    exact ⟨h1,h2⟩
  obtain ⟨F,-,hF,hF'⟩ := h _ (clock_window hT ht) _ (sticky_support X u) j hj hjs
  refine (measureReal_mono ?_).trans hF
  intro f hf
  by_contra hn
  refine hf ?_
  have hr := Units.control_units (unit_pos X) (gear_cont X) ha (hF' f hn)
  rw [mul_div_cancel₀ _ hp.ne', physical_back, hN, hB, marks_flags] at hr
  have e : leftRate (gear X) (u / X.d) = leftRate (velocity X.law X.N (marks ∘ X.B)) (u / X.d) := by
    rw [gear, back_speed]
  rw [e, hN, hB]
  simp only [back_physical X hT]
  exact hr

end Film

end TetrominoDeposition.Mix
