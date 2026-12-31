/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Faces
public import TetrominoDeposition.Sh.AnchorPanelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

/-- Encode the graph of the prices, omitting unavailable pairs. -/
def lists (P : ℤ → ℤ → ℝ → Prop) {m : ℕ} (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :=
  ∀ x y z, P x y z ↔ ∃ i, (x,y) = e i ∧ z = r i

lemma finite_list (P : ℤ → ℤ → ℝ → Prop) {I : Set ℤ} (hi : I.Finite)
    (hf : ∀ x y z, P x y z → x ∈ I ∧ y ∈ I) (hu : ∀ x y u v, P x y u → P x y v → u = v) :
    ∃ (m : ℕ) (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ),
      (∀ i, (e i).1 ∈ I ∧ (e i).2 ∈ I) ∧ lists P e r := by
  let A := {w : ℤ × ℤ | ∃ z, P w.1 w.2 z}
  have ha : A.Finite := (hi.prod hi).subset (by
    rintro ⟨x,y⟩ ⟨z,hz⟩
    exact hf x y z hz)
  let := ha.fintype
  let f := Fintype.equivFin A
  let v (u : A) : ℝ := Classical.choose u.property
  have hv (u : A) : P u.val.1 u.val.2 (v u) := Classical.choose_spec u.property
  refine ⟨_,fun i => (f.symm i).val,v ∘ f.symm,fun i => hf _ _ _ (hv _),?_⟩
  intro x y z
  constructor
  · intro h
    let u : A := ⟨(x,y),z,h⟩
    refine ⟨f u,by dsimp only;rw [Equiv.symm_apply_apply],?_⟩
    rw [comp_apply,Equiv.symm_apply_apply]
    exact hu _ _ _ _ h (hv u)
  · rintro ⟨i,he,rfl⟩
    have h := hv (f.symm i)
    dsimp only at he
    rw [← he] at h
    exact h

def price (Q : Box) (n : Counts) (J : Bool) (a b : Layer) (x y : ℤ) (z : ℝ) :=
  x ∈ inner Q ∧ y ∈ inner Q ∧ IsGreatest (outside Q n J a b x y) z

theorem price_list (Q : Box) (n : Counts) (J : Bool) (a b : Layer) :
    ∃ (m : ℕ) (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ),
      (∀ i, (e i).1 ∈ inner Q ∧ (e i).2 ∈ inner Q) ∧ lists (price Q n J a b) e r :=
  finite_list _ (inner_finite Q) (fun _ _ _ h => ⟨h.1,h.2.1⟩)
    (fun _ _ _ _ h h' => h.2.2.unique h'.2.2)

variable {m : ℕ} {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {t l : ℝ} {n' : Counts}

/-- Compare all histories, including ties, with clocks on the piece
and one price vector determined by the two exterior portions. -/
lemma near_iff (he : lists (price Q n J (before t) (after (t+l))) e r)
    (hc : ∀ u, path n (before t) (after (t+l)) u ↔ path n' (before t) (after (t+l)) u) :
    competitive Q n J (before t) (after (t+l)) h p ↔ AnchorPanel.Near n' t l e r h p := by
  have eq : choices Q n J (before t) (after (t+l)) =
      {s | ∃ u, AnchorPanel.Priced n' t l e r u s} := by
    ext s
    constructor
    · rintro ⟨u,z,hu,hx,hy,hz,rfl⟩
      obtain ⟨i,hi,hv⟩ := (he _ _ _).mp ⟨hx,hy,hz⟩
      exact ⟨u,(hc u).mp hu,i,hi,by rw [hv]⟩
    · rintro ⟨u,hu,i,hi,rfl⟩
      obtain ⟨hx,hy,hz⟩ := (he _ _ _).mpr ⟨i,hi,rfl⟩
      exact ⟨u,_,(hc u).mpr hu,hx,hy,hz,rfl⟩
  unfold competitive
  rw [eq]
  constructor
  · rintro ⟨hp,hx,hy,z,M,hz,hM,ht⟩
    obtain ⟨i,hi,rfl⟩ := (he _ _ _).mp ⟨hx,hy,hz⟩
    exact ⟨_,M,⟨(hc p).mp hp,i,hi,rfl⟩,hM,ht⟩
  · rintro ⟨_,M,⟨hp,i,hi,rfl⟩,hM,ht⟩
    obtain ⟨hx,hy,hz⟩ := (he _ _ _).mpr ⟨i,hi,rfl⟩
    exact ⟨(hc p).mpr hp,hx,hy,_,M,hz,hM,ht⟩

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
