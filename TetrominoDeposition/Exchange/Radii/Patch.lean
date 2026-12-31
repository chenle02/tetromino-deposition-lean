/-
Le Chen. The Patch at one radius and its operations. The copies are exchanged on C_r and
filled on I_r; the change is the one of X10 put in by the filling of the larger hole, kept
where it satisfies `fresh`. The shell, outer and guard events are general here. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Joined
public import TetrominoDeposition.Exchange.Radii.Renew
public import TetrominoDeposition.Exchange.Radii.Windows
public import TetrominoDeposition.Exchange.Radii.Crops
public import TetrominoDeposition.Ordered.InterfacesTarget
import TetrominoDeposition.Exchange.OperationsMeas

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Shells.Variables (side)
open Cell (AxisZ Copies Horizon Tag)
open Graphical (Counts)
open Match (hole Adds windows)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {α : unitInterval} {μ : Measure Clock} {τ : Measure Cut}
  {S : Shells.Variables.Scales} {r D h w L : ℝ} {R : Type} [MeasurableSpace R] {ρ : Measure R}
  {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)} {c : Clock × Clock → R → Clock × Clock}
  {q : Ordered.Weights Pairs} {shell outer guard ready paths options : Set Pairs}

omit [MeasurableSpace R] in
/-- The Patch of one radius r, for the change c of X10 and any events. -/
def patch (hC : Translates C) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (μ : Measure Clock)
    (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (q : Ordered.Weights Pairs) (S : Shells.Variables.Scales) (r D h w L : ℝ)
    (c : Clock × Clock → R → Clock × Clock) (shell outer guard ready paths options : Set Pairs) :
    Ordered.Patch Pairs (Clock × Clock) R (Option Signature) where
  r := radius swap fill q (hole S r D h) (hole S r D 1) shell
    (windowsAt C A N B l good G (windows S r D h w) L μ swap fill (hole S r D h) (hole S r D 1))
  d :=
    { output := renewed (μ.prod μ) (fill (hole S r D h)) shell (output hC A fill (hole S r D 2) c)
      outer := outer
      guard := guard
      arrays := arraysAt C A N B l good G (windows S r D h w) μ swap fill
        (hole S r D h) (hole S r D 1)
      ready := ready }
  paths := paths
  options := options
  works := Work C A N B l good G (windows S r D h w) L μ swap fill (hole S r D h) (hole S r D 1)
  complete := Whole
  signature := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
  sameRegion x y i := SameRegion (windows S r D h w) (systemAt C A N B l x i)
    (systemAt C A N B l y i)

/-- I_r lies in C_r. -/
lemma hole_small (hr : 0 ≤ r) (hh : h ≤ 1) : hole S r D h ≤ hole S r D 1 := by
  intro p
  unfold hole
  split_ifs
  · exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hh hr)
  · exact le_rfl

/-- The clause `Patch.Operations`, for events with the locality of the shell tests. -/
theorem patch_operations [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure ρ] (hC : Translates C)
    (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) (hF : Fine N B A good)
    (hs : Measurable (Cell.stored N B)) (op : Operations C A G swap fill)
    (law : OperationLaws C A G swap fill μ τ) (hr : 0 < r) (h0 : 0 < h) (hh : h < 1/2)
    (hD : 0 ≤ S.W r) (H : Adds S r D pts c) {K : ENNReal}
    (hK : ((Ordered.jointLaw τ μ).prod ρ).map (output hC A fill (hole S r D 2) c) ≤
      K • Ordered.jointLaw τ μ)
    {T : Set Copies} {E : Set Pairs} (hE : ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ E)
    (hT : ∀ x y : Pairs, (∀ k t j, |t| ≤ r/2 →
      (Launch (side k (view C A x)) t j ↔ Launch (side k (view C A y)) t j)) →
        view C A x ∈ T → view C A y ∈ T)
    (hTm : MeasurableSet (view C A ⁻¹' T ∩ E)) (hOm : MeasurableSet outer)
    (hgm : MeasurableSet guard)
    (hO : ∀ x y, (∀ f, fill (hole S r D h) x f = fill (hole S r D h) y f) →
      (x ∈ outer ↔ y ∈ outer))
    (hg : ∀ x y, (∀ f, fill (hole S r D h) x f = fill (hole S r D h) y f) →
      (x ∈ guard ↔ y ∈ guard)) :
    (patch hC A N B l good G μ swap fill q S r D h w L c (view C A ⁻¹' T ∩ E) outer guard ready
      paths options).Operations (Ordered.jointLaw τ μ) (μ.prod μ) ρ q := by
  have hb : hole S r D h ≤ hole S r D 1 := hole_small hr.le (by linarith)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixed_part op law hb
  have hv := Ops.view_meas hm A
  have ho := output_meas hC hm op (b := hole S r D 2) H.meas
  have hV : -(windows S r D h w).u ≤ (windows S r D h w).w := by
    change -(h*r) ≤ h*r
    have := mul_pos h0 hr
    linarith
  have hR : (windows S r D h w).region = {p | p.2 ∈ {x : ℤ | |(x:ℝ)| < D/2 * S.W r}} := rfl
  have near (z : Pairs × R) (k : Bool) {t : ℝ} (ht : |t| ≤ r/2) (j : Tag) :
      Launch (side k (view C A (renewed (μ.prod μ) (fill (hole S r D h)) (view C A ⁻¹' T ∩ E)
        (output hC A fill (hole S r D 2) c) z))) t j ↔ Launch (side k (view C A z.1)) t j := by
    rcases renewed_or (ν := μ.prod μ) (fill := fill (hole S r D h)) (T := view C A ⁻¹' T ∩ E)
      (out := output hC A fill (hole S r D 2) c) z with e | e
    · rw [e]
    · rw [e]; exact output_near hC H z k ht j
  refine
    { swap := f1, twice := f2, fill := f3, overwrite := f4, flip := f5, commute := f6
      shell := hTm, outer := hOm, guard := hgm
      arrays := arrays_meas hF hs op
      windows := windows_meas hF hs hC hv op hR hV
      output := renewed_meas f3.measurable hTm ho
      window_test := fun x i => Iff.rfl
      array_test := fun x y => Iff.rfl
      permute := fun x i => windows_swap op hb x i
      original := ae_of_all _ fun z i => value_self z i
      assign := ae_of_all _ fun x k i => value_swap op x k i
      outer_fill := fun x f hx => (hO _ _ fun f' => op.overwrite _ x f f').2 hx
      unchanged := ae_of_all _ fun z i t x e h1 h2 h3 => ?_
      strip := ?_
      fresh := fun x a => renewed_fresh x a
      outside := fun x y hxy => ⟨hO x y hxy, hg x y hxy, fun a => ?_⟩ }
  · have ht : |t| ≤ r/2 := by
      change -(h*r) ≤ t at h1
      change t < h*r at h2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    exact (near z (!i) ht (x,e)).symm
  · have hac := (Measure.absolutelyContinuous_of_le_smul hK).ae_le hE
    filter_upwards [ae_of_ae_map ho.aemeasurable hac, Measure.quasiMeasurePreserving_fst.ae hE]
      with z h1 h2 hz
    refine ⟨hT _ _ (fun k t j ht => (near z k ht j).symm) hz.1, ?_⟩
    rcases renewed_or (ν := μ.prod μ) (fill := fill (hole S r D h)) (T := view C A ⁻¹' T ∩ E)
      (out := output hC A fill (hole S r D 2) c) z with e | e
    · exact (congrArg (· ∈ E) e).mpr h2
    · exact (congrArg (· ∈ E) e).mpr h1
  · have h1 := renewed_outside (ν := μ.prod μ) (T := view C A ⁻¹' T ∩ E) hxy a
      (change_outside hC op hr hh hD H hxy a)
    exact ⟨h1, arrays_outside hxy h1⟩

open Shells.Variables (Readers inside outside)

/-- The inner shell tests have the locality asked of T. -/
theorem inside_reads (hC : Translates C) {U : Readers} {σ Z : ℝ} {j : ℕ}
    (hj : r = Shells.Variables.radius j) (hr : 0 < r) (hh : h < 1/2) (x y : Pairs)
    (hs : ∀ k t e, |t| ≤ r/2 →
      (Launch (side k (view C A x)) t e ↔ Launch (side k (view C A y)) t e)) :
    view C A x ∈ inside U σ Z D h j → view C A y ∈ inside U σ Z D h j := by
  subst hj
  exact (inside_same (view_regular hC A x) (view_regular hC A y)
    fun k t p ht => hs k t p (by nlinarith)).1

/-- The outer shell tests have the locality asked of the outer event. -/
theorem outside_reads (op : Operations C A G swap fill) {U : Readers} {σ Z : ℝ} {j e : ℕ}
    (hj : r = Shells.Variables.radius j) (he : h * r = Shells.Variables.radius e) (x y : Pairs)
    (hf : ∀ f, fill (hole S r D h) x f = fill (hole S r D h) y f) :
    x ∈ view C A ⁻¹' outside U σ Z D h j ↔ y ∈ view C A ⁻¹' outside U σ Z D h j := by
  subst hj
  exact same_test op (fun _ _ _ _ _ h4 => outside_same he h4) hf

end TetrominoDeposition.Exchange.Radii
