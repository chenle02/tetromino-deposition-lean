/-
Le Chen. The points at which the clause `success` can be used: one set of full measure
carries every property of the output and of its fillings that holds almost surely. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Success

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales side)
open Cell (AxisZ Copies Horizon Tag fillAt)
open Graphical (Counts)
open Match (hole windows Adds Bounds Admitted)

variable {α : unitInterval} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts}
  {B : Clock → Cell.Bits} {l : Bool → Ordered.Offers} {G : Set Pairs}
  {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
  {good : Set Clock} {μ : Measure Clock} [IsProbabilityMeasure μ] {τ : Measure Cut}
  [IsProbabilityMeasure τ] {R : Type} [MeasurableSpace R] {ρ : Measure R}
  [IsProbabilityMeasure ρ] {c : Clock × Clock → R → Clock × Clock} {b b' : Horizon}

omit [IsProbabilityMeasure τ] in
/-- The law of the renewed output, for random cuts. -/
theorem renewed_law (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (hc : Measurable (uncurry c)) {K : ENNReal}
    (hK : ((μ.prod μ).prod ρ).map (uncurry c) ≤ K • μ.prod μ) {T : Set Pairs}
    (hT : MeasurableSet T) :
    ((Ordered.jointLaw τ μ).prod ρ).map (renewed (μ.prod μ) (fill b) T (output hC A fill b' c)) ≤
      (K+1) • Ordered.jointLaw τ μ := by
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have h (a : ℝ) (d : ℤ) : MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val) := by
    rw [Rd.law]; exact (hl α Clock μ N B Rd.clocks a d).1
  exact kept_law (renewed_meas (ν := μ.prod μ) (op.fill_meas b) hT
      (output_meas (A := A) hC hm op (b := b') hc)) (lens_meas (A := A) hC hm)
    (back_meas (A := A) hC hm) hc
    (fun _ => (shift_law hC hC' hm _ _ (h _ _)).prod (shift_law hC hC' hm _ _ (h _ _)))
    (fun _ => (shift_law hC hC' hm _ _ (h _ _)).prod (shift_law hC hC' hm _ _ (h _ _))) hK
    fun z => (renewed_or z).elim .inl fun e => by rw [e]; exact output_or hC op z

omit [IsProbabilityMeasure μ] [MeasurableSpace R] in
/-- The output keeps the cuts, at every point. -/
lemma renewed_cuts (hC : Translates C) (op : Operations C A G swap fill) {T : Set Pairs}
    (z : Pairs × R) :
    (renewed (μ.prod μ) (fill b) T (output hC A fill b' c) z).1 = z.1.1 := by
  rcases renewed_or (ν := μ.prod μ) (fill := fill b) (T := T)
    (out := output hC A fill b' c) z with e | e
  · rw [e]
  · rw [e]
    unfold output
    split_ifs
    · exact (op.cuts b' z.1 _).2
    · rfl

/-- What `success_at` uses of one input and one change besides X10. -/
structure Usable (hC : Translates C) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b e : Horizon) (X' : Clock × Clock)
    (x y : Pairs) : Prop where
  input : Firm C A N B l good G V μ swap fill b e x
  output : Firm C A N B l good G V μ swap fill b e y
  cuts : y.1 = x.1
  seen : view C A y = values X'
  fills : ∀ᵐ f ∂μ.prod μ, view C A (fill b x f) = fillAt b (view C A x) (values f)
  after : ∀ᵐ f ∂μ.prod μ, view C A (fill b y f) = fillAt b (view C A y) (values f) ∧
    Firm C A N B l good G V μ swap fill b e (fill b y f)

omit [IsProbabilityMeasure τ] in
theorem usable_ae (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {S : Scales} {r D h : ℝ} (hr : 0 < r) (hh : h < 1/2) (hW : 0 ≤ S.W r)
    {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)} (H : Adds S r D pts c) {K : ENNReal}
    (hK : ((μ.prod μ).prod ρ).map (uncurry c) ≤ K • μ.prod μ) {T : Set Pairs}
    (hT : MeasurableSet T)
    (hren : ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod ρ,
      Renews (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c) z)
    {V : WindowPair} {e : Horizon}
    (hf : ∀ᵐ z ∂Ordered.jointLaw τ μ, Firm C A N B l good G V μ swap fill (hole S r D h) e z) :
    ∀ᵐ x ∂Ordered.jointLaw τ μ, ∀ᵐ a ∂ρ,
      Usable hC A N B l good G V μ swap fill (hole S r D h) e (c (lens hC A x.1 x.2) a) x
        (renewed (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c) (x,a)) := by
  let out := renewed (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c)
  have mo : Measurable out := renewed_meas (ν := μ.prod μ) (op.fill_meas _) hT
    (output_meas (A := A) hC hm op H.meas)
  have hL := lens_meas (A := A) hC hm
  have hseen : ∀ᵐ x ∂Ordered.jointLaw τ μ, ∀ᵐ a ∂ρ,
      lens hC A (out (x,a)).1 (out (x,a)).2 = c (lens hC A x.1 x.2) a := by
    have m1 : Measurable fun z : Pairs × R => lens hC A (out z).1 (out z).2 := hL.comp mo
    have m2 : Measurable fun z : Pairs × R => c (lens hC A z.1.1 z.1.2) z.2 :=
      H.meas.comp ((hL.comp measurable_fst).prodMk measurable_snd)
    have hs : MeasurableSet {z : Pairs × R |
        lens hC A (out z).1 (out z).2 = c (lens hC A z.1.1 z.1.2) z.2} := by
      have := ((m1.fst.prodMk m2.fst) same_meas).inter ((m1.snd.prodMk m2.snd) same_meas)
      convert this using 1
      ext z
      exact Prod.ext_iff
    have hs' := measurable_measure_prodMk_left (ν := ρ) hs.compl (measurableSet_singleton 0)
    refine (Measure.ae_prod_iff_ae_ae (p := fun x : Pairs => ∀ᵐ a ∂ρ,
      lens hC A (out (x,a)).1 (out (x,a)).2 = c (lens hC A x.1 x.2) a) hs').2 ?_
    filter_upwards [output_plain Rd hC hm op law hr hh hW H hK hren] with o ho
    filter_upwards [ho] with X hX
    filter_upwards [hX] with a ha
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ha)) (Subtype.ext (congrArg Prod.snd ha))
  have hv := Measure.ae_ae_of_ae_prod (law.fresh (hole S r D h))
  have h1 := (hf.and hv).and
    (Measure.ae_ae_of_ae_prod ((law.fill_law (hole S r D h)).quasiMeasurePreserving.ae hf))
  have hac : ((Ordered.jointLaw τ μ).prod ρ).map out ≪ Ordered.jointLaw τ μ :=
    Measure.absolutelyContinuous_of_le_smul (renewed_law Rd hC hm op H.meas hK hT)
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map mo.aemeasurable (hac.ae_le h1))
  filter_upwards [h1, h2, hseen] with x k1 k2 k3
  filter_upwards [k2, k3] with a g1 g2
  exact ⟨k1.1.1, g1.1.1, renewed_cuts hC op (x,a), congrArg values g2, k1.1.2, g1.1.2.and g1.2⟩

omit [IsProbabilityMeasure ρ] in
/-- An event of the randomness loses nothing by leaving out a null set. -/
lemma event_less {q : ENNReal} {H : Set R} (hH : MeasurableSet H) (hq : q ≤ ρ H) {p : R → Prop}
    (hp : ∀ᵐ a ∂ρ, p a) : ∃ H' : Set R, MeasurableSet H' ∧ q ≤ ρ H' ∧ ∀ a ∈ H', a ∈ H ∧ p a := by
  obtain ⟨Z, h1, h2, h3⟩ := conull_meas hp
  refine ⟨H ∩ Z, hH.inter h1, hq.trans (measure_mono_ae ?_), fun a ha => ⟨ha.1, h3 a ha.2⟩⟩
  exact h2.mono fun a ha hx => ⟨hx, ha⟩

end TetrominoDeposition.Exchange.Radii
