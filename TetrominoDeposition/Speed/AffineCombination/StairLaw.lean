/-
Le Chen. Unit A3 AffineCombination: probability transfer for staircase
events. `word` and `TupleGood` depend only on field values at narrow relative
tags (`|y| ≤ W`) and times `≤ T`. On narrow tags `blockFs` equals the stream
increment difference, and agrees a.e. with a fixed measurable slice map
applied to tag-shifted slab pieces `X.piece`. Slab pieces have the same law on
any slab start and integer spatial shift by `kernel_shift_law`, so the
measurable staircase test has one common probability `p_T`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.MeshGeom
public import TetrominoDeposition.Ages.KernelLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages
open TetrominoDeposition.Ages.Diagram

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma arrive_congr_narrow {F₁ F₂ : ClockField} {T : Time} {y : ℤ} (e : Bool)
    (hag : ∀ t : Time, t ≤ T → F₁ (y, e) t = F₂ (y, e) t) (p : Bool × ℕ)
    (hp : p.1 = e) :
    Confined.arrive F₁ T y p = Confined.arrive F₂ T y p := by
  simp only [Confined.arrive, arrival]
  apply congrArg (fun g : ℕ → Time => iInf g)
  funext k
  have he := hag (min (CountingPath.d k) T) (min_le_right _ _)
  rw [hp]
  simp only [he]

lemma word_congr_narrow {W : ℝ} {dP : Time} {cs : List ℤ}
    {F₁ F₂ : ClockField} {y x k : ℤ} {w : Set Time}
    (hc : Diagram.confined W cs y)
    (hag : ∀ (y' : ℤ) (e : Bool), |(y' : ℝ)| ≤ W →
      ∀ t : Time, t ≤ dP → F₁ (y', e) t = F₂ (y', e) t) :
    Confined.word F₁ dP cs y w x k ↔ Confined.word F₂ dP cs y w x k := by
  revert y w x k
  induction cs with
  | nil =>
    intro y x k w hc
    have hy : |(y : ℝ)| ≤ W := by
      have h := hc 0
      simpa [tracedSites] using h
    have harr (p : Bool × ℕ) : Confined.arrive F₁ dP y p =
        Confined.arrive F₂ dP y p :=
      arrive_congr_narrow p.1 (hag y p.1 hy) p rfl
    have hact (p : Bool × ℕ) : Confined.active F₁ dP y w p ↔
        Confined.active F₂ dP y w p := by
      unfold Confined.active
      have hFT := hag y p.1 hy dP le_rfl
      rw [hFT, harr p]
    rw [Confined.word, Confined.word]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun p hp => h3 p ((hact p).mpr hp)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun p hp => h3 p ((hact p).mp hp)⟩
  | cons c cs ih =>
    intro y x k w hc
    have hy : |(y : ℝ)| ≤ W := by
      have h := hc 0
      simpa [tracedSites] using h
    have hc_tail : Diagram.confined W cs (y + c) := by
      intro j
      simpa [tracedSites] using hc (j + 1)
    have harr (p : Bool × ℕ) : Confined.arrive F₁ dP y p =
        Confined.arrive F₂ dP y p :=
      arrive_congr_narrow p.1 (hag y p.1 hy) p rfl
    have hact (p : Bool × ℕ) : Confined.active F₁ dP y w p ↔
        Confined.active F₂ dP y w p := by
      unfold Confined.active
      have hFT := hag y p.1 hy dP le_rfl
      rw [hFT, harr p]
    rw [Confined.word, Confined.word]
    constructor
    · rintro ⟨p, hp, hlast, hread, l, hw, htail⟩
      have hlast₂ : ∀ r, Confined.active F₂ dP y w r →
          Confined.arrive F₂ dP y r ≤ Confined.arrive F₂ dP y p := by
        intro r hr
        rw [← harr r, ← harr p]
        exact hlast r ((hact r).mpr hr)
      have ht := (ih (w := Ioo 0 (Confined.arrive F₁ dP y p)) hc_tail).mp htail
      rw [harr p] at ht
      exact ⟨p, (hact p).mp hp, hlast₂, hread, l, hw, ht⟩
    · rintro ⟨p, hp, hlast, hread, l, hw, htail⟩
      have hlast₁ : ∀ r, Confined.active F₁ dP y w r →
          Confined.arrive F₁ dP y r ≤ Confined.arrive F₁ dP y p := by
        intro r hr
        rw [harr r, harr p]
        exact hlast r ((hact r).mp hr)
      have ht := (ih (w := Ioo 0 (Confined.arrive F₂ dP y p)) hc_tail).mpr htail
      rw [← harr p] at ht
      exact ⟨p, (hact p).mpr hp, hlast₁, hread, l, hw, ht⟩

lemma tupleGood_congr_narrow {dP : Time} {c : ℕ → ℤ} {W : ℝ} {N : ℕ}
    {RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop}
    {F₁ F₂ : Fin N → ClockField}
    (hag : ∀ (k : Fin N) (y' : ℤ) (e : Bool), |(y' : ℝ)| ≤ W →
      ∀ t : Time, t ≤ dP → F₁ k (y', e) t = F₂ k (y', e) t) :
    TupleGood dP c W N RewOK F₁ ↔ TupleGood dP c W N RewOK F₂ := by
  have fwd : ∀ (G₁ G₂ : Fin N → ClockField),
      (∀ (k : Fin N) (y' : ℤ) (e : Bool), |(y' : ℝ)| ≤ W →
        ∀ t : Time, t ≤ dP → G₁ k (y', e) t = G₂ k (y', e) t) →
      TupleGood dP c W N RewOK G₁ → TupleGood dP c W N RewOK G₂ := by
    intro G₁ G₂ hG hg
    obtain ⟨pos, wts, lists, hrew, hconf, hwords⟩ := hg
    refine ⟨pos, wts, lists, hrew, hconf, ?_⟩
    intro k
    exact (word_congr_narrow (hconf k) (hG k)).mp (hwords k)
  exact ⟨fwd F₁ F₂ hag, fwd F₂ F₁ (fun k y' e hy t ht => (hag k y' e hy t ht).symm)⟩

def psField {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (a p : ℝ)
    (z : ℤ) (ω : Ω) : ClockField :=
  fun q => X.piece a p ω (q.1 + z, q.2)

lemma psField_apply {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (a p : ℝ)
    (z : ℤ) (ω : Ω) (q : Tag) (t : Time) :
    psField X a p z ω q t =
      fieldOf (X.N ω) (X.B ω) (q.1 + z, q.2) (X.physical a + min t (X.physical p)) -
      fieldOf (X.N ω) (X.B ω) (q.1 + z, q.2) (X.physical a) := rfl

lemma psField_law {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (a p : ℝ)
    (z : ℤ) : IdentDistrib (psField X a p z) (X.record p) X.law X.law :=
  X.kernel_shift_law a p z

lemma fieldOf_pair_meas : Measurable (fun p : Counts × Bits => fieldOf p.1 p.2) :=
  Measurable.of_eval fun i => (stream_measurable i.2).eval

lemma fieldOf_meas {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) :
    Measurable (fun ω => fieldOf (X.N ω) (X.B ω)) :=
  fieldOf_pair_meas.comp (X.clocks.1.1.prodMk X.clocks.2.1)

lemma psField_meas {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (a p : ℝ)
    (z : ℤ) : Measurable (psField X a p z) := by
  have hp : Measurable (fun ω => X.piece a p ω) :=
    (through_meas _).comp ((restart_meas _).comp (fieldOf_meas X))
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro t
  exact ((measurable_pi_apply t).comp (measurable_pi_apply (q.1 + z, q.2))).comp hp

def pieceExtract (off : ℕ → Time) (rc : ℕ → ℤ) (dP : Time) (N : ℕ)
    (g : ClockField) : Fin N → ClockField :=
  fun k r u =>
    g (r.1 + rc k.val, r.2) (off k.val + min u dP) - g (r.1 + rc k.val, r.2) (off k.val)

lemma pieceExtract_meas (off : ℕ → Time) (rc : ℕ → ℤ) (dP : Time) (N : ℕ) :
    Measurable (pieceExtract off rc dP N) := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro u
  unfold pieceExtract
  fun_prop

lemma blockFs_narrow_val {Ω : Type*} [MeasurableSpace Ω] {ι : Type}
    (X : Diagram Ω) (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ)
    (W : ℝ) (N : ℕ) (i : ι) (ω : Ω) (k : Fin N) (r : Tag) (hr : |(r.1 : ℝ)| ≤ W)
    (u : Time) :
    blockFs X cuts dP c W N i ω k r u =
      fieldOf (X.N ω) (X.B ω) (r.1 + c i k.val, r.2) (cuts k.val + min u dP) -
      fieldOf (X.N ω) (X.B ω) (r.1 + c i k.val, r.2) (cuts k.val) := by
  have hs : Ioc (cuts k.val) (cuts k.val + min u dP) ⊆
      meshA cuts dP c W N i (r.1 + c i k.val, r.2) := by
    intro v hv
    rw [mem_meshA]
    refine ⟨k, ?_, ⟨hv.1, hv.2.trans (add_le_add (le_refl (cuts k.val))
      (min_le_right _ _))⟩⟩
    have he : (r.1 + c i k.val - c i k.val : ℤ) = r.1 := by ring
    rw [he]
    exact hr
  have hcond : cuts k.val ≤ cuts k.val + min u dP ∧
      Ioc (cuts k.val) (cuts k.val + min u dP) ⊆
        meshA cuts dP c W N i (r.1 + c i k.val, r.2) := ⟨le_self_add, hs⟩
  simp only [blockFs, blockObsMap, region, ite_eq_left hcond, clocksOf, fieldOf]

lemma blockFs_ae_pieceExtract {Ω : Type*} [MeasurableSpace Ω]
    (X : Diagram Ω) (a_s p : ℝ) (z : ℤ) (off : ℕ → Time) (rc : ℕ → ℤ)
    (dP : Time) (W : ℝ) (N : ℕ) {ι₁ : Type} (c : ι₁ → ℕ → ℤ) (i : ι₁)
    (hoff : ∀ k : Fin N, off k.val + dP ≤ X.physical p)
    (hc_eq : ∀ k : Fin N, c i k.val = rc k.val + z) :
    ∀ᵐ ω ∂X.law, ∀ (k : Fin N) (r : Tag), |(r.1 : ℝ)| ≤ W → ∀ u : Time,
      blockFs X (fun m => X.physical a_s + off m) dP c W N i ω k r u =
      pieceExtract off rc dP N (psField X a_s p z ω) k r u := by
  filter_upwards [field_paths X.clocks] with ω hf
  intro k r hr u
  let aP := X.physical a_s
  let F : Time → ℕ := fun t =>
    fieldOf (X.N ω) (X.B ω) (r.1 + rc k.val + z, r.2) t
  have hF : Monotone F := by
    have h := hf (r.1 + rc k.val + z, r.2)
    exact h.2
  have hmin1 : min (off k.val + min u dP) (X.physical p) = off k.val + min u dP := by
    apply min_eq_left
    exact (add_le_add (le_refl (off k.val)) (min_le_right _ _)).trans (hoff k)
  have hmin0 : min (off k.val) (X.physical p) = off k.val := by
    apply min_eq_left
    exact le_trans le_self_add (hoff k)
  have hm1 : F aP ≤ F (aP + off k.val) := hF le_self_add
  have hm2 : F (aP + off k.val) ≤ F (aP + (off k.val + min u dP)) :=
    hF (add_le_add (le_refl aP) le_self_add)
  rw [blockFs_narrow_val X _ dP c W N i ω k r hr u]
  rw [hc_eq k]
  simp only [pieceExtract, psField_apply]
  rw [hmin1, hmin0]
  simp only [F, aP, add_assoc] at hm1 hm2 ⊢
  omega

end A3
end Rays
end TetrominoDeposition.Speed
