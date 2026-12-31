/-
Le Chen. A field with the clocks of a box redrawn has two paths at each site, and in the box
the launches and marks of the new clocks. Used for the tests of one slab, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteMarks
public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.SlabTwin

@[expose] public section

open Function Set Filter MeasureTheory
open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical Competition BoxRedraw

lemma cadlag_near {f : Time → ℕ} (hm : Monotone f) (h : ∀ u, ∀ᶠ v in 𝓝[≥] u, f v = f u) :
    IsCadlag f where
  isRightContinuous u := by
    have g : ∀ᶠ v in 𝓝[>] u, f v = f u := nhdsWithin_mono u Ioi_subset_Ici_self (h u)
    exact tendsto_const_nhds.congr' (g.mono fun _ e => e.symm)
  tendsto_nhdsLT u := ⟨_,hm.tendsto_leftLim u⟩

lemma near_comp {f : Time → ℕ} (hc : IsCadlag f) {φ : Time → Time} (hφ : Continuous φ)
    (hm : Monotone φ) (u : Time) : ∀ᶠ v in 𝓝[≥] u, f (φ v) = f (φ u) := by
  obtain ⟨r,hr,h⟩ := right_near hc (φ u)
  have g : ∀ᶠ v in 𝓝[≥] u, φ v < r :=
    nhdsWithin_le_nhds (hφ.continuousAt.eventually (gt_mem_nhds hr))
  filter_upwards [g,self_mem_nhdsWithin] with v hv hu
  exact h _ (hm hu) hv

namespace Slab

variable {S : Set ℤ} {a s : Time} {x y : ClockField}

lemma redraw_sites (has : a ≤ s) (hx : SitePaths x) (hy : SitePaths y) :
    SitePaths (redraw S a s x y) := by
  intro p
  by_cases hp : p.1 ∈ S
  · have e : redraw S a s x y p = fun t => x p (min t a) + (y p (max a (min t s)) - y p a) +
        (x p (max t s) - x p s) := funext fun t => redraw_on has (hx p).1 hp y t
    have hm : Monotone (redraw S a s x y p) := by
      rw [e]
      intro u v huv
      have h₁ := (hx p).2.1 (min_le_min_right a huv)
      have h₂ := (hy p).2.1 (max_le_max_left a (min_le_min_right s huv))
      have h₃ := (hx p).2.1 (max_le_max_right s huv)
      dsimp only; omega
    refine ⟨?_,hm,cadlag_near hm fun u => ?_⟩
    · rw [e]
      simp only [min_eq_left (zero_le (a := a)), min_eq_left (zero_le (a := s)),
        max_eq_left (zero_le (a := a)), max_eq_right (zero_le (a := s)), (hx p).1, Nat.sub_self]
    · rw [e]
      filter_upwards [near_comp (hx p).2.2 (φ := fun t => min t a) (by fun_prop)
          (fun _ _ h => min_le_min_right a h) u,
        near_comp (hy p).2.2 (φ := fun t => max a (min t s)) (by fun_prop)
          (fun _ _ h => max_le_max_left a (min_le_min_right s h)) u,
        near_comp (hx p).2.2 (φ := fun t => max t s) (by fun_prop)
          (fun _ _ h => max_le_max_right s h) u] with v h₁ h₂ h₃
      rw [h₁, h₂, h₃]
  · have e : redraw S a s x y p = x p := funext fun t => redraw_off (hx p).1 hp y t
    rw [e]; exact hx p

lemma redraw_before (has : a ≤ s) (hx : SitePaths x) (p : Tag) {v : Time} (hv : v ≤ a) :
    redraw S a s x y p v = x p v := by
  by_cases hp : p.1 ∈ S
  · rw [redraw_on has (hx p).1 hp, min_eq_left hv, min_eq_left (hv.trans has), max_eq_left hv,
      max_eq_right (hv.trans has)]
    simp
  · exact redraw_off (hx p).1 hp y v

lemma redraw_inside (has : a ≤ s) (hx : SitePaths x) (hy : SitePaths y) {p : Tag}
    (hp : p.1 ∈ S) {v : Time} (hav : a ≤ v) (hvs : v ≤ s) :
    redraw S a s x y p v + y p a = x p a + y p v := by
  rw [redraw_on has (hx p).1 hp, min_eq_right hav, min_eq_left hvs, max_eq_right hav,
    max_eq_right hvs]
  have := (hy p).2.1 hav
  omega

/-- Counts that differ by constants before u have left limits that differ so. -/
lemma left_shift {f g : Time → ℕ} (hf : Monotone f) (hg : Monotone g) {u : Time} (hau : a < u)
    {c d : ℕ} (h : ∀ v, a ≤ v → v < u → f v + c = d + g v) :
    leftLim f u + c = d + leftLim g u := by
  obtain ⟨q₁,h₁,g₁⟩ := left_near hf (bot_le.trans_lt hau)
  obtain ⟨q₂,h₂,g₂⟩ := left_near hg (bot_le.trans_lt hau)
  let q := max a (max q₁ q₂)
  have hq : q < u := max_lt hau (max_lt h₁ h₂)
  rw [← g₁ q ((le_max_left _ _).trans (le_max_right _ _)) hq,
    ← g₂ q ((le_max_right _ _).trans (le_max_right _ _)) hq]
  exact h q (le_max_left _ _) hq

/-- In the box the redrawn field has the launches and marks of y. -/
theorem redraw_fires (has : a ≤ s) (hx : SitePaths x) {n : Counts} (hn : regular n) (B : Bits)
    {i : ℤ} (hi : i ∈ S) {u : Time} (hu : u ∈ Ioc a s) (g : Mark) :
    let z := redraw S a s x (fieldOf n B)
    fires n (marks B) i u g ↔ fires (countsOf z) (marks (markOf z)) i u g := by
  intro z
  have hy := field_sites hn B
  have hz : SitePaths z := redraw_sites has hx hy
  have u0 : 0 < u := bot_le.trans_lt hu.1
  have cn : ∀ v, n i v = fieldOf n B (i,true) v + fieldOf n B (i,false) v := fun v =>
    (congrFun (congrFun (countsOf_field hn B) i) v).symm
  have at_u : ∀ e, z (i,e) u + fieldOf n B (i,e) a = x (i,e) a + fieldOf n B (i,e) u := fun e =>
    redraw_inside has hx hy hi hu.1.le hu.2
  have at_l : ∀ e, leftLim (z (i,e)) u + fieldOf n B (i,e) a =
      x (i,e) a + leftLim (fieldOf n B (i,e)) u := fun e =>
    left_shift (hz _).2.1 (hy _).2.1 hu.1 fun v h₁ h₂ =>
      redraw_inside has hx hy hi h₁ (h₂.le.trans hu.2)
  have lz := counts_left hz i u0
  have ln : leftLim (n i) u = leftLim (fieldOf n B (i,true)) u + leftLim (fieldOf n B (i,false)) u := by
    have := counts_left hy i u0
    rwa [countsOf_field hn] at this
  have cz : countsOf z i u = z (i,true) u + z (i,false) u := rfl
  have t₁ := at_u true; have t₂ := at_u false; have t₃ := at_l true; have t₄ := at_l false
  have nu := cn u
  have hr : ring n i u ↔ ring (countsOf z) i u := by
    refine and_congr_right fun _ => ?_
    rw [ln, nu, lz, cz]; omega
  have hm : ring n i u → markOf z (i,leftLim (countsOf z i) u) = B (i,leftLim (n i) u) := by
    intro h
    have unit := ((hn i).2.2.2.2 u h).1
    have r := mark_read hz (i := i) u0 (by rw [lz, cz]; omega)
    have q := stream_ring (i := i) (t := u) hn B true
    refine Bool.eq_iff_iff.2 (r.trans ⟨fun h' => ?_,fun h' => ?_⟩)
    · exact (q.1 ⟨u0,show leftLim (fieldOf n B (i,true)) u < fieldOf n B (i,true) u by omega⟩).2
    · have := (q.2 ⟨h,h'⟩).2
      change leftLim (fieldOf n B (i,true)) u < fieldOf n B (i,true) u at this
      omega
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨hr.1 h,?_⟩
    simp only [marks]; rw [hm h]
  · rintro ⟨h,rfl⟩
    refine ⟨hr.2 h,?_⟩
    simp only [marks]; rw [hm (hr.2 h)]

/-- A regular field and a redrawn field with its clocks in the slab. -/
theorem redraw_twin (has : a ≤ s) (hx : SitePaths x) (hxa : ∀ j, ¬ ring (countsOf x) j a)
    {n : Counts} (hn : regular n) {B : Bits} (hna : ∀ j, ¬ ring n j a) {i : ℤ} {w k : ℕ}
    (hS : ∀ j : ℤ, |j - i| ≤ w + 4*k → j ∈ S)
    (hd : ∀ y : ℤ, |y - i| ≤ w → ¬ chain n a k y (Ioc a s)) :
    Twin n (countsOf (redraw S a s x (fieldOf n B))) B (markOf (redraw S a s x (fieldOf n B)))
      a s i w k := by
  have hz : SitePaths (redraw S a s x (fieldOf n B)) := redraw_sites has hx (field_sites hn B)
  refine ⟨hna,fun j h => hxa j ⟨h.1,?_⟩,hd,fun j hj u hu g => redraw_fires has hx hn B (hS j hj) hu g⟩
  have e : ∀ v ≤ a, countsOf (redraw S a s x (fieldOf n B)) j v = countsOf x j v := fun v hv =>
    congrArg₂ (· + ·) (redraw_before has hx _ hv) (redraw_before has hx _ hv)
  obtain ⟨q₁,h₁,g₁⟩ := left_near (counts_mono hz j) h.1
  obtain ⟨q₂,h₂,g₂⟩ := left_near (counts_mono hx j) h.1
  have hq : max q₁ q₂ < a := max_lt h₁ h₂
  rw [← g₂ _ (le_max_right _ _) hq, ← e _ hq.le, g₁ _ (le_max_left _ _) hq, ← e a le_rfl]
  exact h.2

end Slab

end TetrominoDeposition.Cell
