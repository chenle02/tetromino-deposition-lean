/-
Le Chen. P:sh-chord A4c. One joint insertion for all child vectors. Book, Chapters 14 and 20.
Adapted from Cell/StripSiblingsProduct, StripSiblingsFold, StripSiblingsFixed,
StripSiblingsSingle, StripSiblingsJoint and StripSiblingsLaw.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Siblings.Invariance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy clippedChild)

namespace Marked.Siblings

abbrev sample (ρ : Measure Film) (n : ℕ) := Measure.pi (fun _ : Fin n => ρ)

variable {n : ℕ} {ρ : Measure Film} [IsProbabilityMeasure ρ]

def split (p : Film × (Fin (n+1) → Film)) : (Film × Film) × (Fin n → Film) :=
  ((p.1,p.2 0),fun j => p.2 j.succ)

lemma split_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving split (ρ.prod (sample ρ (n+1))) ((ρ.prod ρ).prod (sample ρ n)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) 0
  exact (left_assoc ρ ρ (sample ρ n)).comp ((MeasurePreserving.id ρ).prod h)

def advance (X : Film → Film → Film) (p : Film × (Fin (n+1) → Film)) :
    Film × (Fin n → Film) := (X p.1 (p.2 0),fun j => p.2 j.succ)

lemma advance_mp {X : Film → Film → Film}
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) (n : ℕ) :
    MeasurePreserving (advance X) (ρ.prod (sample ρ (n+1))) (ρ.prod (sample ρ n)) :=
  (hx.prod (MeasurePreserving.id _)).comp (split_mp ρ n)

lemma head_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving (fun p : Film × (Fin (n+1) → Film) => (p.1,p.2 0))
      (ρ.prod (sample ρ (n+1))) (ρ.prod ρ) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval _ 0)

lemma triple_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (k : Fin n) :
    MeasurePreserving (fun p : Film × (Fin (n+1) → Film) => ((p.1,p.2 0), p.2 k.succ))
      (ρ.prod (sample ρ (n+1))) ((ρ.prod ρ).prod ρ) :=
  ((MeasurePreserving.id _).prod (measurePreserving_eval _ k)).comp (split_mp ρ n)

lemma insert_succ (X : Fin (n+1) → Film → Film → Film)
    (p : Film × (Fin (n+1) → Film)) :
    insertChildren X p = insertChildren (fun i : Fin n => X i.succ) (advance (X 0) p) := by
  unfold insertChildren
  rw [List.ofFn_succ, List.foldl_cons]
  have e : List.ofFn (fun i : Fin n => i.succ) =
      (List.ofFn (fun i : Fin n => i)).map Fin.succ := by rw [List.map_ofFn]; rfl
  rw [e, List.foldl_map]
  rfl

lemma insert_mp (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ) :
    MeasurePreserving (insertChildren X) (ρ.prod (sample ρ n)) ρ := by
  induction n with
  | zero =>
    have h : insertChildren X = Prod.fst := by funext p; simp [insertChildren]
    rw [h]
    exact measurePreserving_fst
  | succ n ih =>
    rw [show insertChildren X =
        insertChildren (fun i : Fin n => X i.succ) ∘ advance (X 0) from funext (insert_succ X)]
    exact (ih _ (fun i => hx i.succ)).comp (advance_mp (hx 0) n)

lemma insert_flag (X : Fin n → Film → Film → Film) (w : Film → ℝ)
    (hi : ∀ k f g, w (X k f g) = w f) (p : Film × (Fin n → Film)) :
    w (insertChildren X p) = w p.1 := by
  induction n with
  | zero => simp [insertChildren]
  | succ n ih =>
    rw [insert_succ, ih _ (fun i => hi i.succ)]
    exact hi 0 _ _

lemma insert_fixed (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    {D : Film → ℝ} (hi : ∀ i, unchanged ρ (X i) D) :
    ∀ᵐ p ∂ρ.prod (sample ρ n), D (insertChildren X p) = D p.1 := by
  induction n with
  | zero => exact .of_forall fun p => by simp [insertChildren]
  | succ n ih =>
    have h₁ := (head_mp ρ n).quasiMeasurePreserving.ae (hi 0)
    have h₂ := (advance_mp (hx 0) n).quasiMeasurePreserving.ae
      (ih _ (fun i => hx i.succ) (fun i => hi i.succ))
    filter_upwards [h₁,h₂] with p hp hp'
    rw [insert_succ]
    exact hp'.trans hp

/-- Commutation lets the designated insertion pass the earlier siblings.
The exceptional sets are pulled back by measure-preserving coordinate maps. -/
lemma single (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    (comm : ∀ i j, i ≠ j → ∀ f g h, X i (X j f h) g = X j (X i f g) h)
    (k : Fin n) {D : Film → ℝ} (hi : ∀ i, k ≠ i → unchanged ρ (X i) D) :
    ∀ᵐ p ∂ρ.prod (sample ρ n), D (insertChildren X p) = D (X k p.1 (p.2 k)) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    have ha := advance_mp (hx 0) n
    cases k using Fin.cases with
    | zero =>
      have ht := insert_fixed (fun i : Fin n => X i.succ) (fun i => hx i.succ)
        (fun i => hi i.succ (Fin.succ_ne_zero i).symm)
      filter_upwards [ha.quasiMeasurePreserving.ae ht] with p hp
      rw [insert_succ]
      exact hp
    | succ k =>
      have ht := ih (fun i : Fin n => X i.succ) (fun i => hx i.succ)
        (fun i j hij => comm i.succ j.succ (fun e => hij (Fin.succ_injective _ e))) k
        (fun i h => hi i.succ (fun e => h (Fin.succ_injective _ e)))
      have hm := (insertFirst_mp (hx k.succ)).comp (triple_mp ρ k)
      filter_upwards [ha.quasiMeasurePreserving.ae ht,
        hm.quasiMeasurePreserving.ae (hi 0 (Fin.succ_ne_zero k))] with p hp hp'
      rw [insert_succ]
      refine hp.trans ?_
      change D (X k.succ (X 0 p.1 (p.2 0)) (p.2 k.succ)) = _
      rw [comm k.succ 0 (Fin.succ_ne_zero k)]
      exact hp'

variable {μ : Measure Mark}
  {W : ℕ} {s l : Time} {B : ℝ} {Φ : Catalogue → ℝ}

/-- One full-measure event suffices for every child and every strip index. -/
lemma joint (hc : Inputs μ ρ frames flags) (t : Time) (hs : (n:Time)*l = s)
    (hW : 0 < W) (hB : 0 ≤ B) (hΦ : MemLp (Φ ∘ tape) 2 ρ) (L : ℕ)
    (v : Fin n → SlideList) (Z : Fin n → Catalogue → ℝ)
    (hv : ∀ k, endsBy (v k) l) :
    let h := fun k : Fin n => (k.val:Time)*l
    let a := fun k => t+h k
    let X := fun k => refreshChild (a k) l (v k)
    let D := fun k => filmDiff ρ (a k) l (v k) W L (Z k)
    (∀ k, Measurable (Z k) ∧ (∀ᵐ f ∂ρ,
      Z k (tape f) = clippedChild ρ tape Φ t s (h k) l B (tape f) ∧
      |Z k (tape f)| ≤ 2*B)) →
    ∀ᵐ p ∂ρ.prod (sample ρ n), ∀ k i,
      D k i (insertChildren X p) = D k i (X k p.1 (p.2 k)) := by
  intro h a X D hz
  have hh (k : Fin n) : h k + l ≤ s := (StripVisits.endpoint k l).trans_eq hs
  have hx (k : Fin n) : MeasurePreserving (uncurry (X k)) (ρ.prod ρ) ρ :=
    refreshChild_mp hc _ _ _
  have comm : ∀ i j, i ≠ j → ∀ f g r, X i (X j f r) g = X j (X i f g) r :=
    fun i j hij => commute (apart hij t l) _ _
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => single X hx comm k ?_
  intro j hkj
  have he : a j + l ≤ t+s := by
    rw [show a j = t + h j from rfl, add_assoc]
    exact add_le_add_right (hh j) _
  have hsep := apart hkj t l
  obtain ⟨hm,hz'⟩ := hz k
  have hclip := clip hc hΦ (hh k) (show t ≤ a j from le_self_add) he hsep
    (v j) (Z := Z k) (hz'.mono fun _ hf => hf.1)
  exact sibling hc hsep (hv k) hW hB hm (hz'.mono fun _ hf => hf.2) hclip L i

/-- For a fixed exterior, each whole strip vector uses one fresh coordinate. -/
lemma independent (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    (D : Fin n → ℤ → Film → ℝ) (hd : ∀ k i, Measurable (D k i)) (f : Film) :
    iIndepFun (fun k (g : Fin n → Film) i => D k i (X k f (g k))) (sample ρ n) := by
  refine iIndepFun_pi (μ := fun _ : Fin n => ρ)
    (X := fun k g i => D k i (X k f g)) (fun k => Measurable.aemeasurable ?_)
  exact Measurable.of_eval fun i =>
    (hd k i).comp ((hx k).measurable.comp measurable_prodMk_left)

end Marked.Siblings

end TetrominoDeposition.Sh.Link
