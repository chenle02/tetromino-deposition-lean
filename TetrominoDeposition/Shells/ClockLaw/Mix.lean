/-
Le Chen. The launches after a window of one copy is replaced by another. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ClockLawTarget
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon splice)
open Graphical (Counts regular ring)

/-- One stored half on the support of the clock law. -/
def Half (h : RecordZ) : Prop :=
  ∃ (n : Counts) (b : Cell.Bits), regular n ∧ h = Cell.storeField (Cell.fieldOf n b)

lemma regular_iff {X : AxisZ} : RegularAxis X ↔ Half X.1 ∧ Half X.2 := by
  constructor
  · rintro ⟨n, m, b, c, hn, hm, rfl⟩
    exact ⟨⟨n, b, hn, rfl⟩, ⟨m, c, hm, rfl⟩⟩
  · rintro ⟨⟨n, b, hn, h₁⟩, ⟨m, c, hm, h₂⟩⟩
    exact ⟨n, m, b, c, hn, hm, Prod.ext h₁ h₂⟩

/-- A strict increase of the count at time t. -/
def Jump (h : RecordZ) (p : Tag) (t : ℝ≥0) : Prop := 0 < t ∧ ∀ s < t, h p s < h p t

lemma Half.paths {h : RecordZ} (hh : Half h) (p : Tag) : h p 0 = 0 ∧ Monotone (h p) := by
  obtain ⟨n, b, hn, rfl⟩ := hh
  have hs := ((Cell.decomposition n hn b).2 p.2).1 p.1
  refine ⟨?_, fun s t hst => ?_⟩
  · change ((Cell.stream p.2 n b p.1 0 : ℕ) : ℤ) = 0
    rw [hs.1]; rfl
  · change ((Cell.stream p.2 n b p.1 s : ℕ) : ℤ) ≤ (Cell.stream p.2 n b p.1 t : ℕ)
    exact_mod_cast hs.2.1 hst

lemma ring_jump {f : Counts} {i : ℤ} (hf : Monotone (f i)) (t : ℝ≥0) :
    ring f i t ↔ 0 < t ∧ ∀ s < t, f i s < f i t := by
  refine and_congr_right fun ht => ⟨fun h s hs => (hf.le_leftLim hs).trans_lt h, fun h => ?_⟩
  have : (𝓝[<] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio' (a := t) ⟨0, ht⟩]
    exact self_mem_Iic
  have hl := hf.tendsto_leftLim t
  rw [nhds_discrete, tendsto_pure] at hl
  obtain ⟨s, hs, hst⟩ := (hl.and self_mem_nhdsWithin).exists
  exact hs ▸ h s hst

lemma Half.ring {h : RecordZ} (hh : Half h) (p : Tag) (t : ℝ≥0) :
    ring (fun i u => (h (i, p.2) u).toNat) p.1 t ↔ Jump h p t := by
  have hp := hh.paths p
  have h0 (s : ℝ≥0) : 0 ≤ h p s := hp.1 ▸ hp.2 (zero_le (a := s))
  rw [ring_jump (fun s t hst => Int.toNat_le_toNat (hp.2 hst))]
  refine and_congr_right fun _ => forall₂_congr fun s _ => ?_
  change (h p s).toNat < (h p t).toNat ↔ h p s < h p t
  have h1 := h0 s
  have h2 := h0 t
  omega

/-- Copy the window (a,b] of y into x, at each tag. -/
def mix (a b : Horizon) (x y : RecordZ) : RecordZ :=
  (Cell.halfSwap a (Cell.halfSwap b (x, y))).1

lemma mix_apply {a b : Horizon} (h : ∀ p, a p ≤ b p) (x y : RecordZ) (p : Tag) (t : ℝ≥0) :
    mix a b x y p t = x p (min t (a p)) + (y p (min t (b p)) - y p (min t (a p))) +
      (x p t - x p (min t (b p))) := by
  have e : min (min t (a p)) (b p) = min t (a p) := min_eq_left ((min_le_right _ _).trans (h p))
  simp only [mix, Cell.halfSwap, splice, e]
  ring

lemma jump_congr {f g : ℝ≥0 → ℤ} (hf : Monotone f) (hg : Monotone g) {c t : ℝ≥0} (hc : c < t)
    (h : ∀ s, c ≤ s → s < t → f t - f s = g t - g s) :
    (∀ s < t, f s < f t) ↔ ∀ s < t, g s < g t := by
  constructor <;> intro H s hs
  · have hr : max s c < t := max_lt hs hc
    have := H _ hr; have := h _ (le_max_right s c) hr; have := hg (le_max_left s c)
    omega
  · have hr : max s c < t := max_lt hs hc
    have := H _ hr; have := h _ (le_max_right s c) hr; have := hf (le_max_left s c)
    omega

variable {a b : Horizon} {x y : RecordZ}

lemma mix_inside (h : ∀ p, a p ≤ b p) (hy : Half y) (hm : Half (mix a b x y))
    {p : Tag} {t : ℝ≥0} (h1 : a p < t) (h2 : t ≤ b p) : Jump (mix a b x y) p t ↔ Jump y p t := by
  refine and_congr_right fun _ => jump_congr (hm.paths p).2 (hy.paths p).2 h1 fun s hs hst => ?_
  rw [mix_apply h, mix_apply h, min_eq_right h1.le, min_eq_right hs, min_eq_left h2,
    min_eq_left (hst.le.trans h2)]
  ring

lemma mix_before (h : ∀ p, a p ≤ b p) (hx : Half x) (hm : Half (mix a b x y))
    {p : Tag} {t : ℝ≥0} (h1 : t ≤ a p) : Jump (mix a b x y) p t ↔ Jump x p t := by
  refine and_congr_right fun ht => jump_congr (hm.paths p).2 (hx.paths p).2 ht fun s _ hst => ?_
  have h2 := h1.trans (h p)
  rw [mix_apply h, mix_apply h, min_eq_left h1, min_eq_left (hst.le.trans h1), min_eq_left h2,
    min_eq_left (hst.le.trans h2)]
  ring

lemma mix_beyond (h : ∀ p, a p ≤ b p) (hx : Half x) (hm : Half (mix a b x y))
    {p : Tag} {t : ℝ≥0} (h1 : b p < t) : Jump (mix a b x y) p t ↔ Jump x p t := by
  refine and_congr_right fun _ => jump_congr (hm.paths p).2 (hx.paths p).2 h1 fun s hs hst => ?_
  have h2 := (h p).trans hs
  rw [mix_apply h, mix_apply h, min_eq_right h1.le, min_eq_right hs,
    min_eq_right ((h p).trans h1.le), min_eq_right h2]
  ring

end TetrominoDeposition.Shells.Fresh
