/-
Le Chen. T:sh-order, I13e–g. D3. One favourable collection works with every realization
of its union. Book, Chapter 20. Adapts Sh.AnchorCrossings.Collection.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Winning

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {e H : ℝ} {k : ℕ} {z : Fin k → Datum}
variable {θ : ℝ} {u : Fin k → ℕ → ℝ} {U : p.Idx → Points} {X Y : Clock}

def panelBoxes (p : Panels) (F : Finset p.Idx) (j : Fin p.K) :=
  F.filter fun b => b.1 = j

lemma Fine.count (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (j : Fin p.K) : (p.panelBoxes (p.family z u) j).card ≤ k := by
  let g (i : Fin k) := p.chosen (z i) (u i) j j.isLt (f.grid (hz.1 i) j.isLt)
  have sub : p.panelBoxes (p.family z u) j ⊆ Finset.univ.image g := by
    intro b hb
    obtain ⟨hb',hj⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,hk⟩ := (Finset.mem_filter.mp hb').2
    rw [hj] at hi hk
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Prod.ext hj
      (Prod.ext (Subtype.ext hi) hk)).symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (by rw [Finset.card_univ,Fintype.card_fin]))

def Compatible (p : Panels) (F : Finset p.Idx) : Prop :=
  (∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → (p.region b).apart (p.region b')) ∧
  ∀ j, (p.panelBoxes F j).card ≤ 2

/-- Realization of a compatible collection needs only separation of times
between different boxes. The single-box tests give all the other conditions. -/
lemma Samples.realize_family (hs : p.Samples U) (hx : p.Single U X)
    {F : Finset p.Idx} (hf : p.Compatible F)
    (sep : ∀ b b' : p.Idx, b ≠ b' → (p.region b).apart (p.region b') →
      ∀ q ∈ U b, ∀ q' ∈ U b', q.1 ≠ q'.1) :
    ∃ Y, Adds (⋃ b ∈ F, U b) X Y := by
  have fin : (⋃ b ∈ F, U b).Finite :=
    F.finite_toSet.biUnion (fun b _ => (hs b).1)
  apply realize X fin
  · intro q hq h
    obtain ⟨b,-,hb⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨Z,hz,-⟩ := hx b
    have ht := (hz.2 q.1 q.2).mpr (.inr hb)
    rw [h] at ht
    exact Selected.zero_quiet _ _ ht
  · intro q hq
    obtain ⟨b,-,hb⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨Z,hz,-⟩ := hx b
    exact hz.1 q hb
  · intro q hq q' hq' ht
    obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨b',hb',h'⟩ := Set.mem_iUnion₂.mp hq'
    by_cases he : b = b'
    · subst b'
      obtain ⟨Z,hz,-⟩ := hx b
      exact (show More X.1 Z.1 (U b) from ⟨(hs b).1,hz.2,Z.2⟩).eq_of_time h h' ht
    · exact (sep _ _ he (hf.1 b hb b' hb' he) q h q' h' ht).elim

/-- This implication is deterministic. The construction of a law for the actual
draw must separately ensure Adds, including absence of collisions. -/
theorem Fine.collection (f : p.Fine c C δ e H θ) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι ≤ 4) (W : ι → Clock) (hi : ∀ i, p.input c (W i).1)
    (he : ∀ i j, Agree p.core (W i).1 (W j).1) (hs : p.Samples U)
    (hx : ∀ b i, ∃ Z, Adds (U b) (W i) Z ∧ p.success b Z.1)
    (hk : k ≤ 2) (hz : Allowed p.D δ p.d z) :
    ∃ F : Finset p.Idx, p.Compatible F ∧ ∀ i Y, Adds (⋃ b ∈ F, U b) (W i) Y →
      p.succeeds z e p.gain H (⋃ b ∈ F, U b) Y.1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨∅,⟨by simp,fun j => by simp [panelBoxes]⟩,fun i => isEmptyElim i⟩
  | inr h =>
    have hh (j : Fin k) : Allowed p.D δ p.d (fun _ : Fin 1 => z j) :=
      ⟨fun _ => hz.1 j,fun a b ha => (ha.ne (Subsingleton.elim a b)).elim⟩
    choose v hv using fun j => f.track ι hι W hi he U hs hx (z j) (hh j)
    have hrun (i : ι) : p.Run z v δ U (W i) :=
      fun j => ⟨(hv j).2.2.1,(hv j).2.1 i⟩
    refine ⟨p.family z v,⟨f.apart hz,fun j => (f.count hz j).trans hk⟩,?_⟩
    rw [← bundle_eq]
    exact fun i _ ha => f.succeeds hz hs (hi i) ha (hrun i)

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
