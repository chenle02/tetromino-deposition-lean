/-
Le Chen. The change is kept only where it satisfies the clause `fresh`: almost every
filling with the shell test after the change has it before. This condition reads a point and
its change through their fillings only. It holds almost everywhere, so nothing is lost. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Change
public import TetrominoDeposition.Exchange.Radii.Crops
import TetrominoDeposition.Exchange.Radii.Windows
import TetrominoDeposition.Exchange.OperationsLaws

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

section General

variable {Ω F R : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace R]
  {ν : Measure F} {fill : Ω → F → Ω} {T : Set Ω} {out : Ω × R → Ω}

/-- The clause `fresh` at one point and one randomness. -/
def Renews (ν : Measure F) (fill : Ω → F → Ω) (T : Set Ω) (out : Ω × R → Ω) (z : Ω × R) : Prop :=
  ∀ᵐ f ∂ν, fill (out z) f ∈ T → fill z.1 f ∈ T

open scoped Classical in
/-- The change where it satisfies `fresh`, and nothing elsewhere. -/
def renewed (ν : Measure F) (fill : Ω → F → Ω) (T : Set Ω) (out : Ω × R → Ω) (z : Ω × R) : Ω :=
  if Renews ν fill T out z then out z else z.1

omit [MeasurableSpace Ω] [MeasurableSpace R] in
lemma renewed_or (z : Ω × R) :
    renewed ν fill T out z = z.1 ∨ renewed ν fill T out z = out z := by
  unfold renewed
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

omit [MeasurableSpace Ω] [MeasurableSpace R] in
/-- The clause `fresh`, at every point. -/
theorem renewed_fresh (x : Ω) (a : R) :
    ∀ᵐ f ∂ν, fill (renewed ν fill T out (x,a)) f ∈ T → fill x f ∈ T := by
  unfold renewed
  split_ifs with h
  · exact h
  · exact .of_forall fun _ => id

theorem renewed_meas [SFinite ν] (hf : Measurable (uncurry fill)) (hT : MeasurableSet T)
    (ho : Measurable out) : Measurable (renewed ν fill T out) := by
  classical
  have h1 : MeasurableSet {q : (Ω × R) × F | fill (out q.1) q.2 ∈ T → fill q.1.1 q.2 ∈ T} :=
    MeasurableSet.imp (hf.comp ((ho.comp measurable_fst).prodMk measurable_snd) hT)
      (hf.comp (measurable_fst.fst.prodMk measurable_snd) hT)
  have h2 : MeasurableSet {z | Renews ν fill T out z} :=
    measurable_measure_prodMk_left (ν := ν) h1.compl (measurableSet_singleton 0)
  exact Measurable.ite h2 ho measurable_fst

omit [MeasurableSpace Ω] [MeasurableSpace R] in
/-- The part on the outputs of the clause `outside`. -/
theorem renewed_outside {x y : Ω} (h : ∀ f, fill x f = fill y f) (a : R)
    (ho : ∀ f, fill (out (x,a)) f = fill (out (y,a)) f) (f : F) :
    fill (renewed ν fill T out (x,a)) f = fill (renewed ν fill T out (y,a)) f := by
  have e : Renews ν fill T out (x,a) ↔ Renews ν fill T out (y,a) := by
    simp only [Renews, h, ho]
  unfold renewed
  by_cases hx : Renews ν fill T out (x,a)
  · rw [ite_eq_left hx, ite_eq_left (e.1 hx), ho]
  · rw [ite_eq_right hx, ite_eq_right fun g => hx (e.2 g)]
    exact h f

end General

open Shells Shells.Fresh
open Shells.Variables (side)
open Cell (AxisZ Copies Horizon Tag fillAt)
open Match (hole Adds)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {S : Shells.Variables.Scales} {r D h : ℝ}
  {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
  {c : Clock × Clock → R → Clock × Clock} {b : Horizon}

/-- The change adds nothing at the times |t| ≤ r/2, at every point. -/
lemma output_near (hC : Translates C) (H : Adds S r D pts c) (z : Pairs × R) (k : Bool)
    {t : ℝ} (ht : |t| ≤ r/2) (j : Tag) :
    Launch (side k (view C A (output hC A fill b c z))) t j ↔
      Launch (side k (view C A z.1)) t j := by
  have e (y : Pairs) : side k (view C A y) = (side k (lens hC A y.1 y.2)).1 := by
    cases k <;> rfl
  rw [e, e]
  unfold output
  split_ifs with hk
  · have h1 : lens hC A (trial hC A fill b c z).1 (trial hC A fill b c z).2 =
      target hC A c z := hk
    rw [h1]
    refine (H.adds _ _ k t j).trans ⟨fun g => g.resolve_right fun hn => ?_, .inl⟩
    have := ((H.inside _ _ k).2 _ hn).1
    exact absurd ht (not_le.2 this)
  · rfl

/-- The fillings of two pairs with the same launches at |t| ≤ a, where they are exact, have the
same launches there. -/
lemma filled_near (hC : Translates C) {x y : Pairs} {f : Clock × Clock} {a : ℝ}
    (h : ∀ k t j, |t| ≤ a → (Launch (side k (view C A x)) t j ↔ Launch (side k (view C A y)) t j))
    (hx : view C A (fill b x f) = fillAt b (view C A x) (values f))
    (hy : view C A (fill b y f) = fillAt b (view C A y) (values f)) (k : Bool) (t : ℝ) (j : Tag)
    (ht : |t| ≤ a) : Launch (side k (view C A (fill b x f))) t j ↔
      Launch (side k (view C A (fill b y f))) t j := by
  have rx := view_regular hC A x k
  have ry := view_regular hC A y k
  have fx := view_regular hC A (fill b x f) k
  have fy := view_regular hC A (fill b y f) k
  have h1 := h k t j ht
  rw [hx] at fx ⊢
  rw [hy] at fy ⊢
  cases k
  · exact (Ops.refill_launch rx f.2.2 fx t j).trans
      (Iff.trans (by split_ifs; exacts [Iff.rfl, h1]) (Ops.refill_launch ry f.2.2 fy t j).symm)
  · exact (Ops.refill_launch rx f.1.2 fx t j).trans
      (Iff.trans (by split_ifs; exacts [Iff.rfl, h1]) (Ops.refill_launch ry f.1.2 fy t j).symm)

/-- For a shell test that reads the times |t| ≤ r/2, less a null set, the change satisfies
`fresh` almost everywhere. -/
theorem renews_ae {μ : Measure Clock} {τ : Measure Cut} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure τ] {ρ : Measure R} [IsProbabilityMeasure ρ] (hC : Translates C)
    (H : Adds S r D pts c) (law : OperationLaws C A G swap fill μ τ) {b' : Horizon}
    (ho : Measurable (output hC A fill b' c)) {K : ENNReal}
    (hK : ((Ordered.jointLaw τ μ).prod ρ).map (output hC A fill b' c) ≤ K • Ordered.jointLaw τ μ)
    {T : Set Copies} {E : Set Pairs} (hE : ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ E)
    (hT : ∀ x y : Pairs, (∀ k t j, |t| ≤ r/2 →
      (Launch (side k (view C A x)) t j ↔ Launch (side k (view C A y)) t j)) →
        view C A x ∈ T → view C A y ∈ T) :
    ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod ρ,
      Renews (μ.prod μ) (fill b) (view C A ⁻¹' T ∩ E) (output hC A fill b' c) z := by
  have h1 : ∀ᵐ x ∂Ordered.jointLaw τ μ, ∀ᵐ f ∂μ.prod μ,
      view C A (fill b x f) = fillAt b (view C A x) (values f) ∧ fill b x f ∈ E :=
    (Measure.ae_ae_of_ae_prod (law.fresh b)).and
      (Measure.ae_ae_of_ae_prod ((law.fill_law b).quasiMeasurePreserving.ae hE)) |>.mono
      fun x hx => hx.1.and hx.2
  have hac : ((Ordered.jointLaw τ μ).prod ρ).map (output hC A fill b' c) ≪
      Ordered.jointLaw τ μ := Measure.absolutelyContinuous_of_le_smul hK
  have h2 := ae_of_ae_map ho.aemeasurable (hac.ae_le h1)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, h2] with z hz hy
  filter_upwards [hz, hy] with f hf hg hm
  exact ⟨hT _ _ (filled_near hC (fun k t j ht => output_near hC H z k ht j) hg.1 hf.1) hm.1, hf.2⟩

end TetrominoDeposition.Exchange.Radii
