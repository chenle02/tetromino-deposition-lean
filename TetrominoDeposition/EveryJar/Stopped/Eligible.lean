/-
Le Chen. T:line-variance (c), E:jar-rate. Eligibility reads only the launches strictly
before its time. It decides the ancestry after a launch, and has a measurable reader. Book,
Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.StoppedTarget
public import TetrominoDeposition.EveryJar.AncestryClosure
public import TetrominoDeposition.EveryJar.Ancestry.Order
public import TetrominoDeposition.EveryJar.CandidateClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {X Y : JarHistory} {K L : Bits} {t T : Time}

/-- The two histories have the same launches, with the same marks, before t. -/
def samePast (X Y : JarHistory) (t : Time) : Prop :=
  ∀ a v g, v < t → (fires X.1 X.2 a v g ↔ fires Y.1 Y.2 a v g)

lemma samePast.symm (h : samePast X Y t) : samePast Y X t :=
  fun a v g hv => (h a v g hv).symm

lemma samePast.mono (h : samePast X Y t) {s : Time} (hs : s ≤ t) : samePast X Y s :=
  fun a v g hv => h a v g (hv.trans_le hs)

lemma samePast.covers (h : samePast X Y t) {x : ℤ} {v : Time} (hv : v < t)
    (hc : cover X.1 X.2 x v) : cover Y.1 Y.2 x v := by
  obtain ⟨a, g, hf, hx⟩ := hc
  exact ⟨a, g, (h a v g hv).1 hf, hx⟩

lemma samePast.last (h : samePast X Y t) {x a : ℤ} {w : Set Time} {u : Time} {g : Mark}
    (hw : w ⊆ Iio t) (l : Last X.1 X.2 x w u a g) : Last Y.1 Y.2 x w u a g :=
  ⟨l.mem, (h a u g (hw l.mem)).1 l.fire, l.hit,
    fun v hv hc => l.maximal v hv (h.symm.covers (hw hv) hc)⟩

lemma samePast.answer (h : samePast X Y t) {x : ℤ} {w : Set Time} {q : ℕ}
    (hw : w ⊆ Iio t) (hq : Answer raise X.1 X.2 0 0 x w q) : Answer raise Y.1 Y.2 0 0 x w q := by
  induction hq with
  | leaf no => exact .leaf fun v hv hc => no v hv (h.symm.covers (hw hv) hc)
  | node l v _ ih =>
    exact .node (h.last hw l) v fun c hc =>
      ih c hc fun _ hs => lt_trans hs.2 (hw l.mem)

lemma open_past (t : Time) : jarWindow false t ⊆ Iio t := fun _ h => h.2

lemma samePast.value (h : samePast X Y t) (hX : good X.1) (hY : good Y.1) :
    jarValue X.1 X.2 false t = jarValue Y.1 Y.2 false t := by
  funext y
  exact (h.answer (open_past t) (value_answer hX X.2 false t y)).unique reads_raise hY.1
    (value_answer hY Y.2 false t y)

lemma samePast.line (h : samePast X Y t) (hX : good X.1) (hY : good Y.1) {y x : ℤ}
    {w : Set Time} {k : ℕ} (hw : w ⊆ Iio t) (hl : Line X.1 X.2 y w k x) :
    Line Y.1 Y.2 y w k x := by
  induction hl with
  | stop no => exact .stop fun v hv hc => no v hv (h.symm.covers (hw hv) hc)
  | @step y w u a g k x l _ ih =>
    have hu : u < t := hw l.mem
    have hi := ih fun _ hs => lt_trans hs.2 hu
    rw [(h.mono hu.le).value hX hY] at hi
    exact .step (h.last hw l) hi

lemma samePast.ancestor (h : samePast X Y t) (hX : good X.1) (hY : good Y.1) (y : ℤ) :
    jarAncestor X.1 X.2 false t y = jarAncestor Y.1 Y.2 false t y :=
  Line.unique hY.1 (h.line hX hY (open_past t) (selected_spec hX X.2 false t y).1)
    (selected_spec hY Y.2 false t y).1

lemma samePast.eligible (h : samePast X Y t) (hX : good X.1) (hY : good Y.1) (a : ℤ) (g : Mark) :
    jarEligible X t a g = jarEligible Y t a g := by
  have hi : jarInput X t a g = jarInput Y t a g := by rw [jarInput, jarInput, h.value hX hY]
  exact decide_eq_decide.mpr (by rw [hi, h.ancestor hX hY])

lemma jarMasked_good (hX : good X.1) (K : Bits) (e : Bool) : good (jarMasked X K e).1 :=
  (jarSplit X.1 hX X.2 K e).1

lemma masked_past (hX : good X.1) (h : earlierMask X.1 t K L) :
    samePast (jarMasked X K true) (jarMasked X L true) t := by
  intro a v g hv
  refine ((jarSplit X.1 hX X.2 K true).2 a v g).trans
    (Iff.trans ?_ ((jarSplit X.1 hX X.2 L true).2 a v g).symm)
  exact and_congr_right fun hf => by
    rw [show K (a, _) = L (a, _) from h a v hv hf.1]

lemma jarTest_past (hX : good X.1) (h : earlierMask X.1 t K L) (a : ℤ) :
    jarTest X t K a = jarTest X t L a :=
  (masked_past hX h).eligible (jarMasked_good hX K true) (jarMasked_good hX L true) _ _

/-- The chosen site is at an offset between -1 and 4. -/
lemma jarInput_near (X : JarHistory) (t : Time) (a : ℤ) (g : Mark) :
    jarInput X t a g - a ∈ Finset.Icc (-1 : ℤ) 4 := by
  have h := (parent_rule g (shift a (jarValue X.1 X.2 false t))).1
  rw [jarInput, add_sub_cancel_left]
  exact (Finset.mem_filter.1 h).1

lemma eligible_count (X : JarHistory) (t : Time) (g : Mark) (Λ : Finset ℤ) :
    ((Λ.filter fun a => jarEligible X t a g = true).card : ℕ∞) ≤
      6 * (jarDescendants X.1 X.2 false t).encard := by
  classical
  let D := jarDescendants X.1 X.2 false t
  rcases D.finite_or_infinite with hD | hD
  swap
  · change _ ≤ 6 * D.encard
    rw [hD.encard_eq, ENat.mul_top (by norm_num)]
    exact le_top
  let F := Λ.filter fun a => jarEligible X t a g = true
  have hsub : F ⊆ (hD.toFinset ×ˢ Finset.Icc (-1 : ℤ) 4).image fun p => p.1 - p.2 := by
    intro a ha
    refine Finset.mem_image.2 ⟨(jarInput X t a g, jarInput X t a g - a), ?_, sub_sub_cancel _ _⟩
    refine Finset.mem_product.2 ⟨hD.mem_toFinset.2 ?_, jarInput_near X t a g⟩
    have h0 : jarAncestor X.1 X.2 false t (jarInput X t a g) = 0 :=
      of_decide_eq_true (Finset.mem_filter.1 ha).2
    exact h0
  have hc : F.card ≤ 6 * hD.toFinset.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, mul_comm]
    exact le_rfl
  change (F.card : ℕ∞) ≤ 6 * D.encard
  rw [hD.encard_eq_coe_toFinset_card]
  exact_mod_cast hc

/-- The measurable version of eligibility on the horizon T. -/
lemma eligible_reader (T : Time) :
    ∃ A : (JarHistory × Time) × ℤ × Mark → Bool, Measurable A ∧
      ∀ X : JarHistory, good X.1 → ∀ t, t ≤ T → ∀ a g, A ((X, t), a, g) = jarEligible X t a g := by
  obtain ⟨R, hR, hr⟩ := parentReaders T false
  let I := fun z : (JarHistory × Time) × ℤ × Mark =>
    z.2.1 + jarOffset z.2.2 (shift z.2.1 (prior z.1.1.1 z.1.1.2 T z.1.2))
  have hI : Measurable I := by
    refine measurable_from_prod_countable_left fun z => ?_
    obtain ⟨a, g⟩ := z
    refine measurable_const.add ((offset_meas g).comp ?_)
    exact Measurable.of_eval fun i =>
      prior_meas measurable_fst.fst measurable_fst.snd measurable_snd T (i + a)
  have hS : Measurable fun z => (R z).2 := by
    let _ : MeasurableSpace (List (Key × ℤ) × ℤ) := ⊤
    have hm : Measurable R := measurable_to_countable' hR
    exact (show Measurable (Prod.snd : List (Key × ℤ) × ℤ → ℤ) from fun _ _ => trivial).comp hm
  refine ⟨fun z => decide ((R (z.1.1, z.1.2, I z)).2 = 0), ?_, ?_⟩
  · exact (measurable_of_countable fun j : ℤ => decide (j = 0)).comp
      (hS.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hI)))
  · intro X hX t ht a g
    have hi : I ((X, t), a, g) = jarInput X t a g := by
      simp only [I, prior_eq hX X.2 ht, jarInput]
    change decide ((R ((X.1, X.2), t, I ((X, t), a, g))).2 = 0) = _
    rw [hi, hr X.1 hX X.2 t ht]
    rfl

theorem jarEligibility : JarEligibility := by
  refine ⟨eligible_reader, fun X hX t => ⟨fun a g hf j hj => ?_, eligible_count X t, ?_⟩⟩
  · have h := ((parentPaths X.1 hX X.2).2 t).2.2 a g hf (a + j)
    have hp : jarParent a g (shift a (jarValue X.1 X.2 false t)) (a + j) = jarInput X t a g := by
      rw [jarParent, add_sub_cancel_left, ite_eq_left hj]
      rfl
    rw [hp] at h
    simp only [jarDescendants, mem_ofPred_eq, h, jarEligible, decide_eq_true_eq]
  · exact fun K L h a => jarTest_past hX h a

end TetrominoDeposition.EveryJar
