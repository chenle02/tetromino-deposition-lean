/-
Le Chen. T:sh-order. A redraw changes only the half-open box. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.WeightedPrefix
public import TetrominoDeposition.Sh.Contacts.Portion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open AnchorTest (band)
open Cell (Bits ClockField SitePaths fieldOf field_sites counts_mono left_near)
open Cell.Competition (countsOf countsOf_field)
open Cell.BoxRedraw (redraw redraw_off)

/-- Agreement of the old counts through u also preserves the left limit
at u. No deterministic quietness assumption is needed. -/
private lemma ring_before_redraw {x y : ClockField} {u v : Time} (hx : SitePaths x)
    (hy : SitePaths y) (S : Set ℤ) (huv : u ≤ v) (j : ℤ) {r : Time} (hr : r ≤ u) :
    ring (countsOf (redraw S u v x y)) j r ↔ ring (countsOf x) j r := by
  have hz : SitePaths (redraw S u v x y) := Cell.Slab.redraw_sites huv hx hy
  have eq : ∀ t ≤ u, countsOf (redraw S u v x y) j t = countsOf x j t := fun t ht =>
    congrArg₂ (· + ·) (Cell.Slab.redraw_before huv hx _ ht) (Cell.Slab.redraw_before huv hx _ ht)
  refine and_congr_right fun hr0 => ?_
  obtain ⟨q₁,h₁,g₁⟩ := left_near (counts_mono hz j) hr0
  obtain ⟨q₂,h₂,g₂⟩ := left_near (counts_mono hx j) hr0
  have hq : max q₁ q₂ < r := max_lt h₁ h₂
  rw [← g₁ _ (le_max_left _ _) hq, ← g₂ _ (le_max_right _ _) hq,
    eq _ (hq.le.trans hr), eq r hr]

/-- Below and at u compare the counts directly. Above u+ℓ the counts
may have acquired an offset, so use equality of the restarted fields.
At sites outside the band the entire count functions agree. -/
lemma field_change {n m : Counts} (hn : regular n) (hm : regular m) (B M : Bits)
    (u ℓ : Time) (i : ℤ) (w : ℝ) :
    Change (countsOf (redraw (band i w) u (u + ℓ) (fieldOf n B) (fieldOf m M)))
      n u (u + ℓ) i w := by
  let x := fieldOf n B
  let y := fieldOf m M
  let z := redraw (band i w) u (u + ℓ) x y
  have hx : SitePaths x := field_sites hn B
  have hy : SitePaths y := field_sites hm M
  have hu : u ≤ u + ℓ := le_self_add
  have hz : SitePaths z := Cell.Slab.redraw_sites hu hx hy
  have ex : countsOf x = n := countsOf_field hn B
  intro r j hne
  have bad : ¬ (ring (countsOf z) j r ↔ ring (countsOf x) j r) := by
    rw [ex]
    exact hne
  refine ⟨⟨lt_of_not_ge (fun hr => bad (ring_before_redraw hx hy (band i w) hu j hr)),?_⟩,?_⟩
  · refine le_of_not_gt fun hr => bad ?_
    have he := Cell.Slab.redraw_prefix (S := band i w) hu le_rfl hx y
    exact samePrefix_of_restart hz hx he r r ⟨hr,le_rfl⟩ j
  · by_contra hj
    have ej : countsOf z j = countsOf x j := by
      funext t
      exact congrArg₂ (· + ·)
        (redraw_off (a := u) (s := u + ℓ) (hx (j,true)).1 hj y t)
        (redraw_off (a := u) (s := u + ℓ) (hx (j,false)).1 hj y t)
    apply bad
    unfold ring
    rw [ej]

/-- Work on the original product probability space, first fixing the old
record and then drawing the fresh slab. The reconstructed colours are
kept as a witness for measurable tests of the resulting field. -/
lemma field_change_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (h : MarkedClocks 1 P N (fun _ => full))
    (u ℓ : Time) (i : ℤ) (w : ℝ) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂P,
      let z := redraw (band i w) u (u + ℓ) (fieldOf (N x) full) (fieldOf (N y) full)
      let m := countsOf z
      good m ∧ Change m (N x) u (u + ℓ) i w ∧
        ∃ M : Bits, (∀ j, ¬ ring m j u) ∧ fieldOf m M = z := by
  have hu : u ≤ u + ℓ := le_self_add
  filter_upwards [regular_ae h.1,
    Measure.ae_ae_of_ae_prod (Cell.Slab.redraw_real h (band i w) hu u)] with x hx hr
  filter_upwards [regular_ae h.1,hr] with y hy hz
  obtain ⟨n,B,hn,hquiet,he⟩ := hz
  let z := redraw (band i w) u (u + ℓ) (fieldOf (N x) full) (fieldOf (N y) full)
  change z = fieldOf n B at he
  have eq : countsOf z = n := by rw [he,countsOf_field hn.1]
  refine ⟨?_,field_change hx hy full full u ℓ i w,B,?_,?_⟩
  · change good (countsOf z)
    rw [eq]
    exact hn
  · change ∀ j, ¬ ring (countsOf z) j u
    rw [eq]
    exact Cell.Slab.quiet_ring hquiet
  · change fieldOf (countsOf z) B = z
    rw [eq]
    exact he.symm

end TetrominoDeposition.Sh.Contacts
