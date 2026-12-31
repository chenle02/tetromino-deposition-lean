/-
Le Chen. T:sh-order, I13e–g. D3. Identify the selected union on a passing array. Book,
Chapter 20. Adapts Sh.AnchorCrossings.TrialVictory.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Prepared
public import TetrominoDeposition.Sh.UprightCrossings.CollectionOrder

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  {ν : Measure V} {μ : Measure AxisZ} {M c δ σ H e η : ℝ}

def Wins (p : Panels) (c δ e H σ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ X : ι → Clock, (∀ i, p.input c (X i).1) → (∀ i j, Agree p.core (X i).1 (X j).1) →
    ∀ U : p.Idx → Points, p.Samples U →
      (∀ b i, ∃ Y, Adds (U b) (X i) Y ∧ p.success b Y.1) →
    ∀ k : ℕ, k ≤ 2 → ∀ z : Fin k → Datum, Allowed p.D δ p.d z →
      ∃ F ∈ p.choices, ∀ i Y, Adds (⋃ b ∈ F, U b) (X i) Y →
        p.succeeds z (e/2) σ (H+1) (⋃ b ∈ F, U b) Y.1

namespace Trials

variable (w : p.Trials μ M ν)

def points (F : Finset p.Idx) := Compose.points p.core (run w) F.toList
def act (F : Finset p.Idx) := Compose.act p.core (run w) F.toList
def safe (F : Finset p.Idx) := Compose.Safe p.core (run w) F.toList

lemma change (fit : p.Fit c M δ) (F : Finset p.Idx) :
    Change p.core (points w F) (act w F) :=
  Compose.change (ch w) fit.region_sub F.toList

lemma stamped (F : Finset p.Idx) :
    ∀ X x u, u ∈ points w F X x → u.2.2 = true :=
  Compose.marked (ch w) (mark w) p.core F.toList

lemma victory [Fintype ι] (fit : p.Fit c M δ) (win : p.Wins c δ e H σ)
    (hι : Fintype.card ι ≤ 4) {X : ι → Clock} (old : ∀ i, p.input c (X i).1)
    (ha : ∀ i j, Agree p.core (X i).1 (X j).1) {x : p.Idx → V}
    (hp : Passed w X x) {k : ℕ} (hk : k ≤ 2) {z : Fin k → Datum}
    (hz : Allowed p.D δ p.d z) :
    ∃ F ∈ p.choices, ∀ i, safe w F (X i) x ∧
      p.succeeds z (e/2) σ (H+1) (points w F (X i) x) (act w F (X i) x).1 := by
  cases isEmpty_or_nonempty ι with
  | inl ht =>
    obtain ⟨F,hF⟩ := p.choices_nonempty
    exact ⟨F,hF,fun i => isEmptyElim i⟩
  | inr ht =>
    obtain ⟨j⟩ := ht
    let U (b : p.Idx) := pts w b (X j) (x b)
    have hU (b : p.Idx) (i : ι) : pts w b (X i) (x b) = U b := by
      obtain ⟨hl,hr,hs⟩ := fit.region_sub b
      exact (ch w b).reads _ _
        (fun t h z hy => ha i j t ⟨hl.trans h.1,h.2.trans hr⟩ z (hs hy)) _
    have hm : p.Samples U := by
      intro b
      obtain ⟨hf,hh⟩ := (ch w b).inside (X j) (x b)
      exact ⟨hf,fun u hu => ⟨(hh u hu).1,(hh u hu).2,mark w b _ _ _ hu⟩⟩
    have hy : ∀ b i, ∃ Y, Adds (U b) (X i) Y ∧ p.success b Y.1 := by
      intro b i
      rw [← hU b i]
      exact ⟨run w b (X i) (x b),hp.1 b i⟩
    obtain ⟨F,hF,hz'⟩ := win ι hι X old ha U hm hy k hk z hz
    refine ⟨F,hF,fun i => ?_⟩
    have hg := (Compose.pass_iff (ch w) (apart_list hF)
      (fun b _ => (hp.1 b i).1)).mp (hp.2 F hF i)
    obtain ⟨he,_,ha'⟩ := Compose.of_good (ch w) fit.region_sub (apart_list hF) hg
    have eq : points w F (X i) x = ⋃ b ∈ F, U b := by
      unfold points
      rw [he]
      ext a
      simp only [mem_ofPred_eq,Finset.mem_toList,mem_iUnion,hU,exists_prop]
    refine ⟨Compose.safe_of_good (ch w) fit.region_sub hg,?_⟩
    rw [eq]
    exact hz' i _ (eq ▸ (show Adds (points w F (X i) x) (X i) (act w F (X i) x) from ha'))

end Trials

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
