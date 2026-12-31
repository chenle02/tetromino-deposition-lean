/-
Le Chen. `AgeChoiceSupply`: the discarded sets, the meetings at the list
of radii and the visit of the originals to the windows, from the scale (B9), the options and
the meetings at a cut (D9). After `Exchange/Radii/Choice`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
import TetrominoDeposition.Mix.Realize.ChoiceTools
import TetrominoDeposition.Mix.Determinant.Bulk
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Exchange.CommonSiteClosure
import TetrominoDeposition.Exchange.OptionsPairs
import TetrominoDeposition.Exchange.Radii.Choice
import TetrominoDeposition.Exchange.Radii.Meet

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Shells
open Shells.Variables (radius)

theorem ageChoiceSupply : AgeChoiceSupply := by
  classical
  intro scale options meets a b R t₀ H
  obtain ⟨c₀, q, s₀, hc₀, hq, -, low⟩ := scale
  obtain ⟨ρ₀, hρ1, hρ2, O⟩ := options a b R t₀ H
  refine ⟨ρ₀, hρ1, hρ2, fun ρ ζ hζ hζρ hρ₀ D₀ hD₀ => ?_⟩
  have hρ : 0 < ρ := hζ.trans_le hζρ
  obtain ⟨c₁, m₁, f, hc₁, hm₁, O1⟩ := O ρ ζ hρ hρ₀ hζ hζρ
  obtain ⟨ξ, hξ, hξ1, M⟩ := meets a b R t₀ H ρ ζ D₀ (1/50) hρ (by linarith) hζ hζρ hD₀
    (by norm_num) (by norm_num)
  refine ⟨ξ, hξ, hξ1, fun w hw => ?_⟩
  obtain ⟨ξ', c₂, m₂, hξ', hξξ, hc₂, -, M1⟩ := M w hw
  refine ⟨ξ', 2, min c₁ c₂, hξ', hξξ, two_pos, lt_min hc₁ hc₂,
    fun D h τ Λ δ hδ hh hhδ hh16 hτ hΛ hΛD => ?_⟩
  obtain ⟨m₃, big⟩ := eventually_atTop.1 ((bulk_room hρ).and ((cost_beats hc₀ hq hτ).and
    ((nat_power (show (0:ℝ) < 3/4 by norm_num)).eventually_ge_atTop (max t₀ s₀))))
  refine ⟨max (max m₁ m₂) (max (max m₃ (f 8 1 Λ δ w)) 16), ?_⟩
  intro X _ good hG A hA C _ n hn
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, ⟨n3, n4⟩, n5⟩ := hn
  obtain ⟨room, beats, far⟩ := big n n3
  have hn1 : 1 ≤ n := by omega
  have hn16 : (16:ℝ) ≤ n := by exact_mod_cast n5
  have hr1 : (1:ℝ) ≤ n := by linarith
  have hr0 : (0:ℝ) < n := by linarith
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  obtain ⟨ha, hab, hb2, -, -, -⟩ := H
  -- the gap exponent
  have hη : 0 < gapPower a b := lt_min ha (by linarith)
  have hg : exchangeGap a b ζ ρ ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)) :=
    ⟨mul_nonneg hη.le (le_min (by linarith) (by linarith)), le_rfl⟩
  have hg2 : exchangeGap a b ζ ρ ≤ 1/2 := by
    have h1 : gapPower a b ≤ 1/2 := (min_le_left _ _).trans (by linarith)
    have h2 : min (ρ/16) (ζ/8) ≤ 1 := (min_le_left _ _).trans (by linarith)
    exact (mul_le_mul h1 h2 (le_min (by linarith) (by linarith)) (by norm_num)).trans_eq
      (mul_one _)
  -- the discarded sets
  have k1 := fun (l : Ordered.Offers) (hl : l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ)) =>
    O1 Clock X (stickyHor X ζ) good hG A hA n n1 (Determinant.alpha_hor X ζ n) _ hg l
      ((lists_iff _ _ _ _).2 hl)
  have k2 := fun (l : Ordered.Offers) (hl : l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ)) =>
    M1 Clock X (stickyHor X ζ) good hG A hA n n2 (Determinant.alpha_hor X ζ n) _ hg l
      ((lists_iff _ _ _ _).2 hl)
  dsimp only at k1 k2
  simp only [bulk_same] at k1 k2
  choose E Z e1 e2 e3 e4 e5 e6 _ using k1
  choose E' d1 d2 _ d4 using k2
  let bad : Ordered.Offers → Set (Cut × Clock) := fun l =>
    if hl : l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ) then
      lost X ζ ρ n (E l hl) (E' l hl) (Z l hl) else ∅
  have hbad (l : Ordered.Offers) (hl : l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ)) :
      bad l = lost X ζ ρ n (E l hl) (E' l hl) (Z l hl) := dite_eq_left hl
  have small (l : Ordered.Offers) (hl : l.allowed n (A n ^ 2) (exchangeGap a b ζ ρ)) :
      SmallBad X ζ ρ 2 (min c₁ c₂) n (bad l) := by
    rw [hbad l hl]
    exact lost_small X hn1 (e1 l hl) (d1 l hl) (e3 l hl) (e2 l hl) (d2 l hl) (e4 l hl)
  refine ⟨bad, small, fun l hl => ?_⟩
  have hx : ∀ x ∈ keptPairs X ζ ρ good bad n l, ∀ k,
      clockAt x k ∉ E (l k) (hl k) ∧ clockAt x k ∉ E' (l k) (hl k) ∧
        (cutAt x k, clockAt x k) ∉ Z (l k) (hl k) := by
    intro x hx k
    have := (hx k).2.1
    rw [hbad _ (hl k)] at this
    simp only [lost, mem_ofPred_eq, not_or] at this
    exact this.2
  -- the scale at the radii of the list
  have far' : max t₀ s₀ ≤ (n:ℝ) := far.trans
    ((Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)).trans_eq (Real.rpow_one _))
  have rad (i : Fin (Ordered.dyadicCount n ρ)) : (n:ℝ) ^ (3/4:ℝ) ≤ radius (level ρ n i) ∧
      radius (level ρ n i) ≤ (n:ℝ) ^ (1-ρ/4) := by
    have := radius_range (d := 1-ρ/2) (by linarith) hr1 (level_mem i)
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)).trans this.1, this.2⟩
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < radius (level ρ n i) := pow_pos two_pos _
  have cost (i : Fin (Ordered.dyadicCount n ρ)) :
      5 * Real.log (2+n) ^ 4 + 5 ≤ τ * A (radius (level ρ n i)) := by
    have h1 := far.trans (rad i).1
    have h2 := ((low Clock X _ ((le_max_right _ _).trans h1)).2 _
      (hA _ ((le_max_left _ _).trans h1))).1
    refine beats.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h2) hτ.le)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (rad i).1 hq.le) hc₀.le
  have hA1 (i : Fin (Ordered.dyadicCount n ρ)) : 0 < A (radius (level ρ n i)) :=
    zero_lt_one.trans_le (hA _ ((le_max_left _ _).trans (far.trans (rad i).1))).1
  have hlog : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  have slack (i : Fin (Ordered.dyadicCount n ρ)) :
      5 * cutSlack X n ≤ τ * (A (radius (level ρ n i)) / X.d) := by
    rw [cutSlack, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [cost i]) hd.le
  have slack' (i : Fin (Ordered.dyadicCount n ρ)) :
      (1 + 2 * Real.log (2+n) ^ 3) / X.d ≤ τ * (A (radius (level ρ n i)) / X.d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((cube_le hlog).trans (cost i)) hd.le
  have hslack : 0 ≤ cutSlack X n := div_nonneg (by positivity) hd.le
  -- the room about the cut, in physical time
  have rooms (x : Pairs) (hxV : x ∈ keptPairs X ζ ρ good bad n l)
      (i : Fin (Ordered.dyadicCount n ρ)) (k : Bool) :
      8 * (radius (level ρ n i) / X.α) ≤ (cutAt x k).1 ∧
        8 * (radius (level ρ n i) / X.α) ≤ stickyHor X ζ n - (cutAt x k).1 := by
    obtain ⟨r1, r2⟩ := room _ _ (hxV k).1 _ (rad i).2
    dsimp only at r1 r2
    refine ⟨?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ hα, mul_comm (cutAt x k).1]; exact r1
    · rw [← mul_div_assoc, div_le_iff₀ hα, sub_mul, mul_comm (cutAt x k).1,
        mul_comm (stickyHor X ζ n), Determinant.alpha_hor]
      exact r2
  -- the sites of the lists
  have sites : 4 * (n:ℝ) ^ exchangeGap a b ζ ρ * A n ^ 2 ≤ (n:ℝ) ^ (2:ℝ) := by
    have hAn := hA n ((le_max_left _ _).trans far')
    have h1 := ((low Clock X n ((le_max_right _ _).trans far')).2 _ hAn).2
    have h2 : A n ^ 2 ≤ n := (pow_le_pow_left₀ (zero_le_one.trans hAn.1) h1 2).trans_eq
      (Real.sq_sqrt hr0.le)
    have h3 : (n:ℝ) ^ exchangeGap a b ζ ρ ≤ Real.sqrt n :=
      (Real.rpow_le_rpow_of_exponent_le hr1 hg2).trans_eq (Real.sqrt_eq_rpow _).symm
    have h4 : 4 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
    have h5 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hr0.le
    have e : (n:ℝ) ^ (2:ℝ) = n * n := by rw [Real.rpow_two, sq]
    rw [e]
    refine mul_le_mul ?_ h2 (by positivity) hr0.le
    calc 4 * (n:ℝ) ^ exchangeGap a b ζ ρ ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = n := h5
  have hsum : (n:ℝ) ^ (2:ℝ) + (n:ℝ) ^ (4:ℝ) ≤ (n:ℝ) ^ (6:ℝ) := by
    have a1 : (n:ℝ) ^ (2:ℝ) ≤ (n:ℝ) ^ (4:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have a2 : (n:ℝ) ^ (6:ℝ) = (n:ℝ) ^ (2:ℝ) * (n:ℝ) ^ (4:ℝ) := by
      rw [← Real.rpow_add hr0]; norm_num
    have a3 : (2:ℝ) ≤ (n:ℝ) ^ (2:ℝ) := by rw [Real.rpow_two]; nlinarith
    have a4 : (0:ℝ) ≤ (n:ℝ) ^ (4:ℝ) := by positivity
    have a5 := mul_le_mul_of_nonneg_right a3 a4
    rw [a2]
    linarith
  refine
    { regular := kept_meas X hG fun k => (small _ (hl k)).1
      support := kept_support X hG hn1 fun k q hk => by
        rw [hbad _ (hl k)] at hk
        by_contra hc
        exact hk (Or.inl hc)
      meetings := fun x hxV k => ?_
      slack := slack
      original := fun x hxV i k => ?_
      visit := fun x hxV i k => ?_ }
  · obtain ⟨g1, g2, g3⟩ := hx x hxV k
    refine count_fits (fun j => unmetAt X C (stickyHor X ζ n) l A D₀ ξ ξ' w k j) ?_
    by_cases hS : (systemAt C (stickyHor X ζ n) X.N X.B l x k).Admissible
    · have paths := (e5 _ (hl k) _ g1 _ (hxV k).1 g3 (hxV k).2.2).1
      refine le_trans ?_ (d4 _ (hl k) _ g2 _ (hxV k).1 paths
        (systemAt C (stickyHor X ζ n) X.N X.B l x k).axis hS)
      exact Nat.cast_le.2 (Finset.card_le_card fun j hj => by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.2⟩)
    · rw [Finset.filter_false_of_mem fun j _ g => hS g.1]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  · intro s j hS hu
    obtain ⟨g1, -, g3⟩ := hx x hxV k
    obtain ⟨p1, p2⟩ := e5 _ (hl k) _ g1 _ (hxV k).1 g3 (hxV k).2.2
    have near := p2 s.axis hS
    obtain ⟨w1, w2⟩ := allowed_window (hl k) sites
    have hcut : |((cutAt x k).2:ℝ)| ≤ (n:ℝ) ^ (4:ℝ) := (hxV k).1.2.2
    have site : ∀ z : ℤ, z ∈ siteWindow 0 ((n:ℝ) ^ (2:ℝ)) →
        |(z:ℝ) - (cutAt x k).2| ≤ (n:ℝ) ^ (6:ℝ) := by
      intro z hz
      change |(z:ℝ) - 0| ≤ _ at hz
      rw [sub_zero] at hz
      exact (abs_sub _ _).trans (by linarith)
    obtain ⟨r1, r2⟩ := rooms x hxV i k
    exact
      { good := hS
        room := ⟨r1, r2, div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hα.le⟩
        sites := ⟨fun j => site _ (w1 j), site _ w2⟩
        paths := p1.mono (by
          have h5 := slack i
          change _ ≤ τ * (A (radius (level ρ n i)) / X.d)
          linarith)
        options := fun o ho J p c hp => ((near o ho J p c hp).1).trans
          (add_le_add le_rfl (slack' i))
        meets := by
          by_contra hc
          exact hu ⟨hS, hc⟩ }
  · intro s u hS hP
    obtain ⟨g1, -, g3⟩ := hx x hxV k
    obtain ⟨r1, r2⟩ := rooms x hxV i k
    have hu : 0 < u.r := div_pos (hr i) hα
    have st := e6 _ (hl k) 8 1 Λ δ w le_rfl one_pos hδ hw n4 _ g1 _ (hxV k).1 g3 (hxV k).2.2
      s.axis hS _ (level_mem i) hP h hh hhδ (by linarith)
    have hhr : h * u.r ≤ 8 * u.r := mul_le_mul_of_nonneg_right (by linarith) hu.le
    exact ⟨⟨hhr.trans r1, hhr.trans r2⟩, units_catch hu (pow_pos (hA1 i) 2) hh (by linarith) hΛD
      (hhr.trans r1) (hhr.trans r2) st⟩

end TetrominoDeposition.Mix.Realize
