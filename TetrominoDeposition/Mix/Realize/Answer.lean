/-
Le Chen. Unit D11 of plan (c): from the change of one radius to the clause `success` of a
patch, for any test P of the two fields and any test O of an original system. The proofs of
the fixed-fraction unit X11 use its tests in this way only. Book, Chapter 19. After
`Exchange/Radii/Success` and `Exchange/Radii/Served`.
-/
module

public import TetrominoDeposition.Exchange.Radii.Served

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Realize

open Exchange Exchange.Radii
open Shells Shells.Fresh
open Shells.Variables (Scales side)
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill fillAt)
open Graphical (Counts)
open Match (hole windows Adds Agrees assigned)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {μ : Measure Clock} {S : Scales} {r D h w L : ℝ}

/-- Every admitted filling of the changed clocks X' agrees with the originals s, for the test P. -/
def ServesFor (P : Copies → Prop) (S : Scales) (r D h w L : ℝ) (X X' : Clock × Clock)
    (s : Bool → System) : Prop :=
  ∀ f : Copies, P (fillAt (hole S r D h) (values X) f) →
    ∀ (k i : Bool) (t : System), t.Admissible →
      t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
      t.axis = assigned S r D (fillAt (hole S r D h) (values X') f) k i →
      Agrees (windows S r D h w) L (s i) t

/-- What the matching says at one pair of clocks, for the test P of the fields, the test O of an
original system and the slack L. -/
def Answers {R : Type} [MeasurableSpace R] (ρ : Measure R) (c : Clock × Clock → R → Clock × Clock)
    (g : Set (Clock × Clock)) (P : Copies → Prop) (O : System → Prop) (S : Scales)
    (r D h w q L : ℝ) (X : Clock × Clock) : Prop :=
  X ∈ g → ∀ s : Bool → System, (∀ k, (s k).axis = (side k X).1 ∧ O (s k)) → P (values X) →
    ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧
      ∀ a ∈ H, ServesFor P S r D h w L X (c X a) s

/-- The input is aligned with every firm point that is a filling of the changed clocks. -/
theorem served_aligned [IsProbabilityMeasure μ] (hF : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {P : Copies → Prop} {x y : Pairs} {X' : Clock × Clock}
    {f : Copies}
    (H : ServesFor P S r D h w L (lens hC A x.1 x.2) X' fun k => systemAt C A N B l x (!k))
    (hx : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) x)
    (hy : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) y)
    (hxy : y.1 = x.1) (hv : view C A y = fillAt (hole S r D h) (values X') f)
    (ha : P (fillAt (hole S r D h) (view C A x) f)) (hrh : 0 < h*r)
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
theorem answer_at [IsProbabilityMeasure μ] (hF : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {P : Copies → Prop}
    {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Clock × Clock → R → Clock × Clock} (HA : Adds S r D pts c) (hr : 0 < r) (h0 : 0 < h)
    (hh : h < 1/2) {x y : Pairs} {a : R}
    (H : ServesFor P S r D h w L (lens hC A x.1 x.2) (c (lens hC A x.1 x.2) a)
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
    (ha : P (view C A x))
    (hroom : ∀ k, h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1) :
    let sg := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
    let ok (y : Pairs) := ∀ k i, Work C A N B l good G (windows S r D h w) L μ swap fill
      (hole S r D h) (hole S r D 1) y k i ∧ Whole (sg x i i) ∧ sg y k i = sg x i i
    ok y ∧ ∀ᵐ f ∂μ.prod μ, P (view C A (fill (hole S r D h) x f)) →
      ok (fill (hole S r D h) y f) := by
  intro sg ok
  have hrh : 0 < h*r := mul_pos h0 hr
  constructor
  · intro k i
    refine served_aligned hF hC op H hx hy hxy (f := view C A x) ?_ ?_ hrh hroom k i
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
    refine served_aligned hF hC op H hx h2.2 ((op.cuts _ y f).2.trans hxy) (f := values f) ?_ ?_
      hrh hroom k i
    · rw [h2.1, hv]
    · rwa [← h1]

variable {α : unitInterval} [IsProbabilityMeasure μ] {τ : Measure Cut} [IsProbabilityMeasure τ]
  {R : Type} [MeasurableSpace R] {ρ : Measure R} [IsProbabilityMeasure ρ]
  {c : Clock × Clock → R → Clock × Clock}

/-- The clause `success`: at almost every input whose clocks about the cuts are in the set of X10,
whose originals pass its tests and whose view is admitted. -/
theorem answer_ae (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (hF : Fine N B A good)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {S : Scales} {r D h w : ℝ} (hr : 0 < r) (h0 : 0 < h) (hh : h < 1/2) (hW : 0 ≤ S.W r)
    {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)} (HA : Adds S r D pts c) {M : ENNReal}
    (hM : ((μ.prod μ).prod ρ).map (uncurry c) ≤ M • μ.prod μ) {T : Set Pairs}
    (hT : MeasurableSet T)
    (hren : ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod ρ,
      Renews (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c) z)
    (hf : ∀ᵐ z ∂Ordered.jointLaw τ μ, Firm C A N B l good G (windows S r D h w) μ swap fill
      (hole S r D h) (hole S r D 1) z)
    {g : Set (Clock × Clock)} {P : Copies → Prop} {O : System → Prop} {q L : ℝ}
    (hO : ∀ s, O s → 8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest)
    (HX : ∀ᵐ X ∂μ.prod μ, Answers ρ c g P O S r D h w q L X) :
    let out := renewed (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c)
    let sg := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
    let ok (x y : Pairs) := ∀ k i, Work C A N B l good G (windows S r D h w) L μ swap fill
      (hole S r D h) (hole S r D 1) y k i ∧ Whole (sg x i i) ∧ sg y k i = sg x i i
    ∀ᵐ x ∂Ordered.jointLaw τ μ, lens hC A x.1 x.2 ∈ g →
      (∀ k, O (systemAt C A N B l x k)) →
      P (view C A x) →
      ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧ ∀ a ∈ H,
        ok x (out (x,a)) ∧ ∀ᵐ f ∂μ.prod μ,
          P (view C A (fill (hole S r D h) x f)) →
            ok x (fill (hole S r D h) (out (x,a)) f) := by
  intro out sg ok
  filter_upwards [lens_ae (A := A) (τ := τ) Rd hC hm HX,
    usable_ae Rd hC hm op law hr hh hW HA hM hT hren hf] with x h1 h2 hg ho ha
  obtain ⟨H, m1, m2, m3⟩ := h1 hg (fun k => systemAt C A N B l x (!k))
    (fun k => ⟨by cases k <;> rfl, ho _⟩) ha
  obtain ⟨H', n1, n2, n3⟩ := event_less m1 m2 h2
  refine ⟨H', n1, n2, fun a haH => ?_⟩
  obtain ⟨k1, u⟩ := n3 a haH
  have hroom (k : Bool) : h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1 := by
    obtain ⟨q1, q2⟩ := hO _ (ho k)
    have e1 : 8*r ≤ (cutAt x k).1 := q1
    have e2 : 8*r ≤ A - (cutAt x k).1 := q2
    constructor <;> nlinarith
  exact answer_at hF hC op HA hr h0 hh
    (fun f hf k i u' b1 b2 b3 b4 b5 => m3 a k1 f hf k i u' b1 b2 b3 b4 b5)
    u.input u.output u.cuts u.seen u.fills u.after ha hroom

end TetrominoDeposition.Mix.Realize
