/-
Le Chen. The clause `success` of `Ordered.Matching` at one point: the conclusion of X10
for the clocks about the cuts aligns the input with the output and with almost all its
fillings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Extra
public import TetrominoDeposition.Exchange.Radii.Joined
import TetrominoDeposition.Exchange.OperationsLaws

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Shells.Variables (Scales side)
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill fillAt)
open Graphical (Counts)
open Match (hole windows Adds Bounds Admitted Agrees assigned)

/-- A filling by launches that are there already changes nothing. -/
lemma fill_same {b : Horizon} {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y)
    (h : ∀ (t : ℝ) p, |t| ≤ b p → (Launch X t p ↔ Launch Y t p)) : refill b Y X = Y := by
  have half (e : Bool) : splice b (side e Y) (side e X) = side e Y := by
    have k : splice b 0 (side e X) = splice b 0 (side e Y) := by
      refine Match.half_ext (in_half b (half_side hX e)) (in_half b (half_side hY e)) fun p t => ?_
      rw [in_jump b (half_side hX e), in_jump b (half_side hY e)]
      refine and_congr_right fun ht => ?_
      by_cases h0 : 0 < t
      · rw [half_launch hX e p h0, half_launch hY e p h0]
        refine h _ p ?_
        have h1 : (0:ℝ) < t := h0
        have h2 : (t:ℝ) ≤ b p := ht
        split_ifs
        · rwa [abs_of_pos h1]
        · rwa [abs_neg, abs_of_pos h1]
      · exact ⟨fun g => absurd g.1 h0, fun g => absurd g.1 h0⟩
    funext p t
    have := congrFun (congrFun k p) t
    simp only [splice, Pi.zero_apply] at this ⊢
    linarith
  exact Prod.ext (half true) (half false)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {μ : Measure Clock} {S : Scales} {r D h w L : ℝ}

/-- What the comparison uses at one point: it is good, its clocks are read from the counts, and
where the windows have room almost every filling keeps the four signatures. -/
def Firm (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) (z : Pairs) : Prop :=
  z ∈ G ∧ (∀ k i, clockAt (arrange swap c z k i) k ∈ keep N B good) ∧
    ∀ k i, V.u ≤ (cutAt z k).1 → V.w ≤ A - (cutAt z k).1 →
      Held C A N B l good G V μ swap fill b c z k i

theorem firm_ae {α : unitInterval} {τ : Measure Cut} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure τ] (Rd : Reads α μ N B) (hF : Fine N B A good)
    (hg : ∀ᵐ X ∂μ, X ∈ good) (hC : Translates C)
    (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {V : WindowPair} {b c : Horizon} (hbc : b ≤ c) (hu : V.u = V.w) (h0 : 0 ≤ V.w)
    (hb : ∀ j, b j ≤ V.w.toNNReal) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, Firm C A N B l good G V μ swap fill b c z := by
  have hk := keep_ae (τ := τ) Rd hg
  filter_upwards [law.full, hk, (law.swap_law c).quasiMeasurePreserving.ae hk,
    held_ae (l := l) Rd hF hg hC hm op law hbc hu h0 hb] with z h1 h2 h3 h4
  refine ⟨h1, fun k i => ?_, h4⟩
  unfold arrange
  split_ifs
  exacts [h2 k, h3 k]

/-- The conclusion of X10 at the clocks X and their change X'. -/
def Serves (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h w L Rmax : ℝ)
    (X X' : Clock × Clock) (s : Bool → System) : Prop :=
  ∀ f : Copies, Admitted E Φ S v r D h Rmax (fillAt (hole S r D h) (values X) f) →
    ∀ (k i : Bool) (t : System), t.Admissible →
      t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
      t.axis = assigned S r D (fillAt (hole S r D h) (values X') f) k i →
      Agrees (windows S r D h w) L (s i) t

/-- The input is aligned with every firm point that is a filling of the changed clocks. -/
theorem serves_aligned [IsProbabilityMeasure μ] (hF : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {v Rmax : ℝ}
    {x y : Pairs} {X' : Clock × Clock} {f : Copies}
    (H : Serves E Φ S v r D h w L Rmax (lens hC A x.1 x.2) X' fun k => systemAt C A N B l x (!k))
    (hx : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) x)
    (hy : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) y)
    (hxy : y.1 = x.1) (hv : view C A y = fillAt (hole S r D h) (values X') f)
    (ha : Admitted E Φ S v r D h Rmax (fillAt (hole S r D h) (view C A x) f)) (hrh : 0 < h*r)
    (hroom : ∀ k, h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1) (k i : Bool) :
    let sg := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
    Work C A N B l good G (windows S r D h w) L μ swap fill (hole S r D h) (hole S r D 1) y k i ∧
      Whole (sg x i i) ∧ sg y k i = sg x i i := by
  intro sg
  have hc (j : Bool) : cutAt y j = cutAt x j := by simp only [cutAt, hxy]
  have rd {z : Pairs} (hz : Firm C A N B l good G (windows S r D h w) μ swap fill
      (hole S r D h) (hole S r D 1) z) (e : ∀ j, cutAt z j = cutAt x j) (k i : Bool) :
      arrange swap (hole S r D 1) z k i ∈ Ready N B A good G k := by
    refine ⟨arrange_good op hz.1 k i, hz.2.1 k i, ?_⟩
    change 0 < (cutAt (arrange swap (hole S r D 1) z k i) k).1 ∧
      (cutAt (arrange swap (hole S r D 1) z k i) k).1 < A
    rw [arrange_cut op, e]
    have := hroom k
    constructor <;> linarith
  have ry := rd hy hc k i
  have rx := rd hx (fun _ => rfl) i i
  have hA : Agrees (windows S r D h w) L (systemAt C A N B l x i)
      (systemAt C A N B l (arrange swap (hole S r D 1) y k i) k) := by
    have := H f ha (!k) (!i) (systemAt C A N B l (arrange swap (hole S r D 1) y k i) k)
      (ready_admissible hF hC op ry) rfl (by simp [systemAt])
      (by simp only [systemAt, Bool.not_not]; rw [arrange_cut op, hc])
      (by rw [arrange_axis op hy.1, hv])
    simpa only [Bool.not_not] using this
  obtain ⟨g1, g2⟩ := agrees_signature hA
  have hHy := hy.2.2 k i (by rw [hc]; exact (hroom k).1) (by rw [hc]; exact (hroom k).2)
  have hHx := hx.2.2 i i (hroom i).1 (hroom i).2
  have ex : sg x i i = some (signatureOf (windows S r D h w) (systemAt C A N B l x i)) := by
    refine (sign_held hHx).trans ?_
    unfold Signed
    rw [ite_eq_left rx]
    simp [arrange]
  have ey : sg y k i = some (signatureOf (windows S r D h w)
      (systemAt C A N B l (arrange swap (hole S r D 1) y k i) k)) := by
    refine (sign_held hHy).trans ?_
    unfold Signed
    rw [ite_eq_left ry]
  refine ⟨⟨⟨ry, ?_, hA.works⟩, hHy⟩, ⟨_, ex, g1⟩, by rw [ex, ey, g2]⟩
  rw [arrange_cut op, hc]
  exact hroom k

/-- The clause `success` at one input and one change, with the output y seen as the changed
clocks. The points of `paths` are those with an admitted view. -/
theorem success_at [IsProbabilityMeasure μ] (hF : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {v Rmax : ℝ}
    {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Clock × Clock → R → Clock × Clock} (HA : Adds S r D pts c) (hr : 0 < r) (h0 : 0 < h)
    (hh : h < 1/2) {x y : Pairs} {a : R}
    (H : Serves E Φ S v r D h w L Rmax (lens hC A x.1 x.2) (c (lens hC A x.1 x.2) a)
      fun k => systemAt C A N B l x (!k))
    (hx : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) x)
    (hy : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) y)
    (hxy : y.1 = x.1) (hv : view C A y = values (c (lens hC A x.1 x.2) a))
    (hfx : ∀ᵐ f ∂μ.prod μ, view C A (fill (hole S r D h) x f) =
      fillAt (hole S r D h) (view C A x) (values f))
    (hfy : ∀ᵐ f ∂μ.prod μ, view C A (fill (hole S r D h) y f) =
        fillAt (hole S r D h) (view C A y) (values f) ∧
      Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
        (fill (hole S r D h) y f))
    (ha : Admitted E Φ S v r D h Rmax (view C A x))
    (hroom : ∀ k, h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1) :
    let sg := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
    let ok (y : Pairs) := ∀ k i, Work C A N B l good G (windows S r D h w) L μ swap fill
      (hole S r D h) (hole S r D 1) y k i ∧ Whole (sg x i i) ∧ sg y k i = sg x i i
    ok y ∧ ∀ᵐ f ∂μ.prod μ, Admitted E Φ S v r D h Rmax (view C A (fill (hole S r D h) x f)) →
      ok (fill (hole S r D h) y f) := by
  intro sg ok
  have hrh : 0 < h*r := mul_pos h0 hr
  constructor
  · intro k i
    refine serves_aligned hF hC op H hx hy hxy (f := view C A x) ?_ ?_ hrh hroom k i
    · have near (k : Bool) (t : ℝ) (p : Tag) (ht : |t| ≤ hole S r D h p) :
          Launch (side k (lens hC A x.1 x.2)).1 t p ↔
            Launch (side k (c (lens hC A x.1 x.2) a)).1 t p := by
        have h1 : |t| ≤ h*r := by
          unfold hole at ht
          split_ifs at ht
          · rwa [Real.coe_toNNReal _ hrh.le] at ht
          · exact ht.trans hrh.le
        refine Iff.trans ⟨.inl, fun g => g.resolve_right fun hn => ?_⟩ (HA.adds _ _ k t p).symm
        have := ((HA.inside _ _ k).2 _ hn).1
        have h2 : r/2 < |t| := this
        nlinarith
      rw [hv]
      exact (Prod.ext (fill_same (lens hC A x.1 x.2).1.2 (c (lens hC A x.1 x.2) a).1.2 (near true))
        (fill_same (lens hC A x.1 x.2).2.2 (c (lens hC A x.1 x.2) a).2.2 (near false))).symm
    · have e : fillAt (hole S r D h) (view C A x) (view C A x) = view C A x :=
        Prod.ext
          (fill_same (view_regular hC A x true) (view_regular hC A x true) fun _ _ _ => Iff.rfl)
          (fill_same (view_regular hC A x false) (view_regular hC A x false) fun _ _ _ => Iff.rfl)
      rw [e]
      exact ha
  · filter_upwards [hfx, hfy] with f h1 h2 h3 k i
    refine serves_aligned hF hC op H hx h2.2 ((op.cuts _ y f).2.trans hxy) (f := values f) ?_ ?_
      hrh hroom k i
    · rw [h2.1, hv]
    · rwa [← h1]

end TetrominoDeposition.Exchange.Radii
