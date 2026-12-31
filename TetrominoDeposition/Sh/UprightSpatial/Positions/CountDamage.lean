/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountDamage.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountReplay
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountWeight
public import TetrominoDeposition.Cell.SiteRedrawLevels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Function Set Filter MeasureTheory
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical
open IntegerContacts (continuation)
open BarTest (band)
open Cell (ClockField Tag Bits fieldOf clocksOf field_paths region)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition
open Cell.Redraw (prefixAt)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {ρ₀ : ℝ} {r : Time}

lemma box_change {n o : Counts} (hn : regular n) (ho : regular o)
    {u : Time} (hu : u ≤ r) (ζ : ℤ) (w : ℝ) :
    IntegerContacts.Change n (countsOf (redraw (sitesIn ζ w : Set ℤ) u r
      (fieldOf n full) (fieldOf o full))) u r ζ w := by
  have eq : (sitesIn ζ w : Set ℤ) = band ζ w := Set.ext fun _ => mem_sitesIn
  have hc := (IntegerContacts.field_change hn ho full full u (r-u) ζ w).symm
  rwa [add_tsub_cancel_of_le hu,← eq] at hc

lemma damage {n m : Counts} (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (B : Bits) {t age : Time} {ζ i : ℤ} {h : ℝ} {J j l k : ℕ}
    {A A' : Tag → Set Time} {Λ Λ' : Finset ℤ}
    (ch : IntegerContacts.Change n m (lvBot r ρ₀ J) r ζ (lvRad ρ₀ J))
    (hA : ∀ p : Tag, p.1 ∈ Λ → Ioc (lvBot r ρ₀ J) r ⊆ A p)
    (hΛ : ∀ x ∈ sitesIn ζ (lvRad ρ₀ J),
      Finset.Icc (x - 4*((lvDepth ρ₀ J+1:ℕ):ℤ)) (x + 4*((lvDepth ρ₀ J+1:ℕ):ℤ)) ⊆ Λ)
    (hA' : ∀ p : Tag, p.1 ∈ Λ' → Ioc (min (t-age) r) r ⊆ A' p)
    (hΛ' : ∀ x ∈ sitesIn ζ (lvRad ρ₀ J),
      Finset.Icc (x - 4*((k+1:ℕ):ℤ)) (x + 4*((k+1:ℕ):ℤ)) ⊆ Λ')
    (dn : fieldOf n full ∉ deepSet (sitesIn ζ (lvRad ρ₀ J)) (lvDepth ρ₀ J+1) (lvBot r ρ₀ J) r Λ A)
    (dm : fieldOf m B ∉ deepSet (sitesIn ζ (lvRad ρ₀ J)) (lvDepth ρ₀ J+1) (lvBot r ρ₀ J) r Λ A)
    (en : fieldOf n full ∉ deepSet (sitesIn ζ (lvRad ρ₀ J)) (k+1) (min (t-age) r) r Λ' A')
    (em : fieldOf m B ∉ deepSet (sitesIn ζ (lvRad ρ₀ J)) (k+1) (min (t-age) r) r Λ' A')
    (quiet : ∀ x : ℤ, |x-ζ| ≤ (lvWide ρ₀ J:ℤ) →
      |continuation n (lvBot r ρ₀ J) x - continuation n (lvBot r ρ₀ J) ζ| ≤ 2 * (lvWide ρ₀ J:ℝ))
    (hl : 2*(k+1) ≤ l) (hd : (sitesIn ζ (lvRad ρ₀ J)).card * (2*(k+1)) ≤ l) :
    witnessWeight t age h 0 j i (fieldOf n full) ≤
      witnessWeight t age (h + lvLoss ρ₀ J) l j i (fieldOf m B) := by
  have hv := lvBot_le r ρ₀ J
  let q := continuation n (lvBot r ρ₀ J) ζ
  have cl : ∀ a y, |continuation m a y - continuation n a y| ≤
      4 * (lvWide ρ₀ J:ℝ) + lvDepth ρ₀ J := by
    intro a y
    have hK : (0:ℝ) ≤ lvDepth ρ₀ J := Nat.cast_nonneg _
    have hR := lvWide_ge ρ₀ J
    rw [show 4 * (lvWide ρ₀ J:ℝ) + lvDepth ρ₀ J =
      q + 2 * lvWide ρ₀ J + lvDepth ρ₀ J - (q - 2 * lvWide ρ₀ J) by ring]
    refine all_times hp hs hn hm ch hv
      (fun z hz => Replay.no_chain hn.1 full hv hA hΛ dn z (mem_sitesIn.mpr hz))
      (fun z hz => Replay.no_chain hm.1 B hv hA hΛ dm z (mem_sitesIn.mpr hz)) ?_ ?_ ?_ a y
    · linarith [Nat.cast_nonneg (α := ℝ) (lvWide ρ₀ J)]
    · intro z hz
      have hq := (abs_le.mp (quiet z (abs_int_le
        ((show |(z:ℝ)-ζ| ≤ lvRad ρ₀ J from hz).trans (by linarith))))).1
      unfold q
      linarith
    · intro z hz x hx
      have hx' : |(x:ℝ)-z| ≤ lvDepth ρ₀ J := by exact_mod_cast hx
      have hz' : |(z:ℝ)-ζ| ≤ lvRad ρ₀ J := hz
      have hi : |(x:ℝ)-ζ| ≤ lvWide ρ₀ J := (abs_sub_le _ _ _).trans (by linarith)
      exact sub_le_iff_le_add'.mp (abs_le.mp (quiet x (abs_int_le hi))).2
  have depth {a : Counts} (ha : good a) (b : Bits)
      (e : fieldOf a b ∉ deepSet (sitesIn ζ (lvRad ρ₀ J)) (k+1) (min (t-age) r) r Λ' A') :
      t-age ≤ r → ∀ z ∈ band ζ (lvRad ρ₀ J), ¬ chain a (t-age) (k+1) z (Ioc (t-age) r) := by
    intro hv z hz
    have hno := Replay.no_chain ha.1 b (min_le_right _ _) hA' hΛ' e z (mem_sitesIn.mpr hz)
    rwa [min_eq_left hv] at hno
  refine weight_step hp hs hn hm B _ ?_ hl hd
  intro x hx
  rcases move_site hp hs hn hm ch (depth hn full en) (depth hm B em) cl hx with
    stay|⟨z,hz,hz',hnew⟩
  · exact .inl stay
  · exact .inr ⟨z,mem_sitesIn.mpr hz,hz',hnew⟩

end TetrominoDeposition.Sh.UprightSpatial.Positions
