/-
Le Chen. L:mix-a52. The two inputs on one frame of the film: the tests, from
the gain in a box (L:mix-a46), and the usable panels, from L:mix-diameter. The windows lie at
negative times, so all ages are nonnegative.
-/
module

public import TetrominoDeposition.Mix.Spread.Film
import TetrominoDeposition.Shells.GainLinks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.Spread

open Ages (Diagram)
open Cell (AxisZ)
open Cell.PhysicalScale (invScale)
open Shells Shells.Diameter
open Shells.Variables (Scales)
open Repeated (launchSpeed)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

lemma real_snd (A : Set S) : (X.law.prod X.law).real (univ ×ˢ A) = X.law.real A := by
  have := X.prob
  rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]

lemma le_film {A : Set S} {B : Set (S × S)}
    (h : ∀ᵐ w ∂X.law.prod X.law, w.2 ∈ A → w ∈ B) :
    X.law.real A ≤ (X.law.prod X.law).real B := by
  have := X.prob
  rw [← real_snd A]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  exact h.mono fun w h h' => h h'.2

lemma film_le {A : Set S} {B : Set (S × S)}
    (h : ∀ᵐ w ∂X.law.prod X.law, w ∈ B → w.2 ∈ A) :
    (X.law.prod X.law).real B ≤ X.law.real A := by
  have := X.prob
  rw [← real_snd A]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  exact h.mono fun w h h' => ⟨mem_univ _, h h'⟩

lemma regular_film : ∀ᵐ w ∂X.law.prod X.law, Graphical.regular (X.N w.2) :=
  have := X.prob
  Measure.quasiMeasurePreserving_snd.ae (regular_all X)

variable {t₀ t₁ K : ℝ} {E : Scales} {w₀ : ℝ → ℝ} {F : Frame}

/-- **The tests of a frame.** -/
theorem film_tests (h : (spans X t₀ E w₀).Good) {Z p : ℝ} (h₁ : 0 < t₁)
    (hS : ∀ s, t₁ ≤ s → IsScale X s (invScale X.speed s))
    (hG : ∀ t A, t₁ ≤ t → IsScale X t A → ∀ e z : ℝ, 0 ≤ e →
      p ≤ X.law.real (gainIn X e (e + t) (sitesNear z ((K + 4) * A ^ 2))
        (sitesNear z (Z * A ^ 2)) (-((K + 5) * A))))
    (hσ : F.S = spans X t₀ E w₀) (hv : F.v = launchSpeed X) (hK : F.K = K)
    (ht : t₁ / X.α ≤ F.t) (hr : F.u + F.m * F.t ≤ 0) :
    Frame.Tests (filmData X h) F Z p := by
  intro j i hi
  have hα := X.pos
  have ht0 : 0 < F.t := (div_pos h₁ hα).trans_le ht
  have hi1 : (i.1:ℝ) + 1 ≤ F.m := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hi).1)
  have hend : F.u + i.1 * F.t + F.t ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hi1 ht0.le
    linarith
  obtain ⟨e, he⟩ : ∃ e, e = -(X.α * (F.u + i.1 * F.t + F.t)) := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = X.α * F.t := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hα.le hend)
  have ht1 : t₁ ≤ t := htd ▸ (div_le_iff₀' hα).1 ht
  have e₁ : -((e + t) / X.α) = F.u + i.1 * F.t := by
    rw [he, htd]
    field_simp
    ring
  have e₂ : t / X.α = F.t := by rw [htd, mul_div_cancel_left₀ _ hα.ne']
  have hW : F.S.W F.t = invScale X.speed t ^ 2 := by rw [hσ, htd]; rfl
  have hB : X.d * F.S.B F.t = invScale X.speed t := by
    rw [hσ, htd]
    change X.d * (invScale X.speed (X.α * F.t) / X.d) = _
    rw [mul_div_cancel₀ _ (d_pos X).ne']
  let z : ℝ := j * F.R + i.2 * F.W
  obtain ⟨E₀, hE₀⟩ := GainLinks.links_read (F.u + i.1 * F.t) F.t F.v (-((F.K + 5) * F.S.B F.t))
    (siteWindow z ((F.K + 4) * F.S.W F.t)) (siteWindow z ((F.K + 4) * F.S.W F.t))
    (siteWindow z (Z * F.S.W F.t))
  have hg (Y : AxisZ) : F.success Z j i Y ↔ GainLinks.Links (F.u + i.1 * F.t) F.t F.v
      (-((F.K + 5) * F.S.B F.t)) (siteWindow z ((F.K + 4) * F.S.W F.t))
      (siteWindow z ((F.K + 4) * F.S.W F.t)) (siteWindow z (Z * F.S.W F.t)) Y := by
    refine forall₂_congr fun i _ => forall₂_congr fun j _ => exists_congr fun p => ?_
    unfold Interior.InBand panel
    tauto
  refine ⟨E₀, ⟨hE₀.1, fun Y hY => (hE₀.2 Y hY).trans (hg Y).symm⟩,
    GainLinks.links_local le_rfl le_rfl subset_rfl hE₀,
    GainLinks.links_increasing (filmData X h).cut hE₀ _, ?_⟩
  rw [(filmData X h).transport hE₀.1]
  refine (hG t _ ht1 (hS _ ht1) e z he0).trans (le_film ?_)
  filter_upwards [film_support X, regular_film] with w hw hn hh
  change film X w ∈ E₀
  rw [hE₀.2 _ hw.1, ← hg]
  have := gain_of_ages (σ := F.S) (z := z) (A := F.K + 4) (H := F.K + 5) (D := Z) hn he0
    (h₁.le.trans ht1) (by rwa [e₂, hB, hW, hK])
  rw [e₁, e₂, ← hv] at this
  exact this

/-- **The usable panels of a frame.** -/
theorem film_rare (h : (spans X t₀ E w₀).Good) {C : ℝ} (hC : 0 ≤ C) (h₁ : 0 < t₁)
    (hS : ∀ s, t₁ ≤ s → IsScale X s (invScale X.speed s))
    (hP : ∀ (r A e : ℝ) (m : ℕ) (G : Finset ℝ), t₁ ≤ r → IsScale X r A → 0 ≤ e →
      X.law.real (panelsPay X e r A K m G)ᶜ ≤ C * G.card * Real.exp (-m))
    (hσ : F.S = spans X t₀ E w₀) (hv : F.v = launchSpeed X) (hK : F.K = K)
    (ht : t₁ / X.α ≤ F.t) (hr : F.u + F.m * F.t ≤ 0) :
    Frame.Rare (filmData X h) F C := by
  classical
  have hα := X.pos
  have hd := d_pos X
  have ht0 : 0 < F.t := (div_pos h₁ hα).trans_le ht
  obtain ⟨e, he⟩ : ∃ e, e = -(X.α * (F.u + F.m * F.t)) := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = X.α * F.t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = invScale X.speed r := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hα.le hr)
  have hr1 : t₁ ≤ r := hrd ▸ (div_le_iff₀' hα).1 ht
  have hr0 : 0 ≤ r := h₁.le.trans hr1
  have e₂ : r / X.α = F.t := by rw [hrd, mul_div_cancel_left₀ _ hα.ne']
  have hW : F.S.W F.t = A ^ 2 := by rw [hσ, hA, hrd]; rfl
  have hB : X.d * F.S.B F.t = A := by
    rw [hσ, hA, hrd]
    change X.d * (invScale X.speed (X.α * F.t) / X.d) = _
    rw [mul_div_cancel₀ _ hd.ne']
  have hSr := hS r hr1
  rw [← hA] at hSr
  have hA0 : 0 < A ^ 2 := pow_pos (one_pos.trans_le hSr.1) 2
  have hmain := hP r A e F.m (F.boxes.image fun k : ℤ => (k:ℝ) * A ^ 2) hr1 hSr he0
  refine le_trans (le_trans (film_le ?_) hmain) ?_
  · filter_upwards [regular_film] with w hn hbad hpay
    refine hbad fun q hq hj hbox hcost => ?_
    rcases Nat.eq_zero_or_pos F.m with hm | hm
    · exact ⟨∅, Finset.empty_subset _, by simp [hm], by simp⟩
    let x : ℕ → ℤ := fun i => if i < F.m then (q (F.m - 1 - i)).finish else (q 0).start
    have x1 (i : ℕ) (hi : i < F.m) : x i = (q (F.m - 1 - i)).finish := by simp [x, hi]
    have x2 (i : ℕ) (hi : i < F.m) : x (i + 1) = (q (F.m - 1 - i)).start := by
      by_cases h : i + 1 < F.m
      · rw [x1 _ h, hj _ (by omega)]
        congr 2
        omega
      · have : F.m - 1 - i = 0 := by omega
        simp [x, h, this]
    have hc (i : ℕ) (hi : i < F.m) : pathCost X r (q (F.m - 1 - i)).reward =
        X.d * (q (F.m - 1 - i)).cost F.v := by
      rw [hv, hrd]
      exact (panel_cost (hq _ (by omega))).symm
    have chain : panelChain X e r F.m x (fun i => (q (F.m - 1 - i)).reward) w.2 := by
      intro i hi
      have h0 : 0 ≤ e + i * r := by positivity
      have hs : -((e + i * r + r) / X.α) = F.u + (F.m - 1 - i : ℕ) * F.t := by
        have : ((F.m - 1 - i : ℕ) : ℝ) = F.m - 1 - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [this, he, hrd]
        field_simp
        ring
      have hp := hq (F.m - 1 - i) (by omega)
      rw [← hs, ← e₂] at hp
      obtain ⟨m, V, h1, h2⟩ := piece_of_panel hn h0 hr0 hp
      rw [show e + i * r + r = e + (i + 1) * r by ring] at h1
      exact ⟨m, V, h1, by rw [x1 i hi, x2 i hi]; exact h2⟩
    have hx0 : x 0 = (q (F.m - 1)).finish := x1 0 hm
    have start : ∃ c ∈ F.boxes.image fun k : ℤ => (k:ℝ) * A ^ 2, |(x 0 : ℝ) - c| ≤ A ^ 2 := by
      refine ⟨_, Finset.mem_image_of_mem _ hbox, ?_⟩
      rw [hx0, show F.W = A ^ 2 from hW]
      have f1 := Int.floor_le (((q (F.m - 1)).finish : ℝ) / A ^ 2)
      have f2 := Int.lt_floor_add_one (((q (F.m - 1)).finish : ℝ) / A ^ 2)
      rw [le_div_iff₀ hA0] at f1
      rw [div_lt_iff₀ hA0] at f2
      rw [abs_le]
      constructor <;> nlinarith
    have total : ∑ i ∈ Finset.range F.m, pathCost X r (q (F.m - 1 - i)).reward ≤ F.m * A := by
      rw [Finset.sum_congr rfl fun i hi => hc i (Finset.mem_range.1 hi),
        Finset.sum_range_reflect (fun j => X.d * (q j).cost F.v), ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hcost hd.le).trans_eq ?_
      rw [← hB]
      ring
    obtain ⟨I, hI, hcard, hgood⟩ := hpay x _ chain start total
    refine ⟨I.image fun i => F.m - 1 - i, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.card_image_of_injOn]
      · exact_mod_cast hcard
      · intro i hi j hj hij
        have h1 := Finset.mem_range.1 (hI hi)
        have h2 := Finset.mem_range.1 (hI hj)
        dsimp only at hij
        omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      have h1 := Finset.mem_range.1 (hI hi)
      obtain ⟨g1, g2⟩ := hgood i hi
      rw [x1 i h1, x2 i h1] at g1
      rw [hc i h1] at g2
      constructor
      · rw [History.displacement, Int.cast_sub, abs_sub_comm, hK, show F.W = A ^ 2 from hW]
        exact g1
      · refine le_of_mul_le_mul_left ((Eq.le ?_).trans g2) hd
        rw [hK, ← hB]
        change X.d * -(K * F.S.B F.t) = _
        ring
  · have : ((F.boxes.image fun k : ℤ => (k:ℝ) * A ^ 2).card : ℝ) ≤ F.boxes.card := by
      exact_mod_cast Finset.card_image_le
    gcongr

end TetrominoDeposition.Mix.Spread
