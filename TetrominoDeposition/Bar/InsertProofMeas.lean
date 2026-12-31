/-
Measurable insertion for the edge-first bar. The cut clock can be zero or
beyond the horizon. All observations are on the original good clocks.
The integer score and winner arguments follow Exchange.PriceTable.DoubleMeas.
-/
module

public import TetrominoDeposition.Bar.InsertProofRoutes
public import TetrominoDeposition.Exchange.PriceTable.DoubleMeas

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical hiding top
open Cell
open Ages.Insert (addRing)
open Exchange.PriceTable.DoubleRing
  (top top_value disc sup_value real wb_value best best_eq best_value clock_meas
    site_meas left_value ring_value)

universe u

namespace InsertProof

variable {X : Type u} [MeasurableSpace X] {N : X → Counts} {f : X → ℝ} {z : X → ℤ}

/-- All level sets of the passage on a moving window. -/
private def Values (n : X → Counts) (s t : X → Time) : Prop :=
  ∀ (x y : ℤ) (v : WithBot ℤ),
    Measurable fun ω => passage (n ω) edgeMarks (s ω) (t ω) x y = v

private lemma select_value {P : X → Prop} {F G H : X → WithBot ℤ} (v : WithBot ℤ)
    (hp : Measurable P) (hf : Measurable fun x => F x = v) (hg : Measurable fun x => G x = v)
    (h1 : ∀ x, P x → H x = F x) (h2 : ∀ x, ¬ P x → H x = G x) :
    Measurable fun x => H x = v := by
  have he : (fun x => H x = v) = fun x => (P x ∧ F x = v) ∨ (¬ P x ∧ G x = v) := by
    funext x
    by_cases h : P x
    · simp [h, h1 x h]
    · simp [h, h2 x h]
  rw [he]
  exact (hp.and hf).or (hp.not.and hg)

private lemma values_from (hc : CutScoresMeas.{u}) (hN : Measurable N)
    (hg : ∀ x, good (N x)) (hf : Measurable f) (t : Time) :
    Values N (fun x => (f x).toNNReal) (fun _ => t) := by
  intro i y v
  obtain ⟨h⟩ := (hc X N (fun _ => edgeMarks) f univ hN measurable_const hf
    MeasurableSet.univ (fun x _ => hg x) i y).1 t
  exact wb_value (F := fun x => passage (N x) edgeMarks (f x).toNNReal t i y) h v

private lemma values_fixed (hc : CutScoresMeas.{u}) (hN : Measurable N)
    (hg : ∀ x, good (N x)) (s t : Time) : Values N (fun _ => s) (fun _ => t) := by
  simpa only [Real.toNNReal_coe] using
    values_from hc hN hg (f := fun _ => (s : ℝ)) measurable_const t

private lemma before_value (hc : CutScoresMeas.{u}) (hN : Measurable N)
    (hg : ∀ x, good (N x)) (hf : Measurable f) (s : Time) (i y v : ℤ) :
    Measurable fun x => BarBefore (N x) s (f x).toNNReal i y v := by
  refine Measurable.exists fun p => measurable_const.and (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (clock_meas hf))
  · exact measurableSet_setOfPred.mp (measurableSet_le (left_value hN hf y)
      ((measurable_pi_apply _).comp (site_meas hN y)))
  · exact values_fixed hc hN hg s (Real.toNNReal p) i y v

private lemma open_value (hc : CutScoresMeas.{u}) (hN : Measurable N) (hg : ∀ x, good (N x))
    (hf : Measurable f) (s : Time) (i y : ℤ) (v : WithBot ℤ) :
    Measurable fun x => passOpen (N x) s (f x).toNNReal i y = v := by
  have hp : Measurable fun x => s < (f x).toNNReal :=
    measurableSet_setOfPred.mp (measurableSet_lt measurable_const (clock_meas hf))
  refine select_value v hp (top_value (Z := fun x =>
    {k | BarBefore (N x) s (f x).toNNReal i y k}) (before_value hc hN hg hf s i y) v)
    (values_fixed hc hN hg s s i y v) (fun x hx => (openByPast _ (hg x)).1 s _ hx i y) ?_
  intro x hx
  change top _ = top (weightsAt _ _ _ _ _ _)
  unfold weightsAt
  rw [Ioo_eq_empty_of_le (not_lt.mp hx), Ioc_self]

private lemma update_value (hc : CutScoresMeas.{u}) (hN : Measurable N) (hg : ∀ x, good (N x))
    (hf : Measurable f) (s : Time) (i y : ℤ) (v : WithBot ℤ) :
    Measurable fun x => ringValue (N x) s (f x).toNNReal i y = v := by
  have h := open_value hc hN hg hf s i
  exact disc (F := fun x => (passOpen (N x) s (f x).toNNReal i y,
      passOpen (N x) s (f x).toNNReal i (y-1), passOpen (N x) s (f x).toNNReal i (y+1)))
    (fun w => by
      simp only [Prod.ext_iff]
      exact (h y _).and ((h (y-1) _).and (h (y+1) _)))
    fun w => max (w.1 + ((4 : ℤ) : WithBot ℤ))
      (max (w.2.1 + ((3 : ℤ) : WithBot ℤ)) (w.2.2 + ((3 : ℤ) : WithBot ℤ))) = v

private def insN (N : X → Counts) (f : X → ℝ) (z : X → ℤ) (x : X) : Counts :=
  addRing (z x) (f x).toNNReal (N x)

private lemma ins_to (hc : CutScoresMeas.{u}) (hN : Measurable N) (hg : ∀ x, good (N x))
    (hf : Measurable f) (hz : Measurable z) (s : Time) :
    Values (insN N f z) (fun _ => s) (fun x => (f x).toNNReal) := by
  intro i y v
  have hp : Measurable fun x => s < (f x).toNNReal ∧
      (ring (N x) y (f x).toNNReal ∨ y = z x) :=
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (clock_meas hf))).and
      ((ring_value hN hg hf y).or (measurableSet_setOfPred.mp
        (measurableSet_eq_fun measurable_const hz)))
  refine select_value v hp (update_value hc hN hg hf s i y v)
    (open_value hc hN hg hf s i y v) ?_ ?_
  · intro x hx
    unfold insN
    rw [(insertValue _ (hg x) _ _ _ hx.1 i y).1, ite_eq_left hx.2]
  · intro x hx
    unfold insN
    by_cases hs : s < (f x).toNNReal
    · rw [(insertValue _ (hg x) _ _ _ hs i y).1, ite_eq_right (fun h => hx ⟨hs, h⟩)]
    · rw [(insertAvoid _ (hg x) _ _ _ _ i y).1 (Or.inl (not_lt.mp hs))]
      change top (weightsAt _ _ _ _ _ _) = top _
      unfold weightsAt
      rw [Ioc_eq_empty hs, Ioo_eq_empty_of_le (not_lt.mp hs)]

private lemma ins_from (hc : CutScoresMeas.{u}) (hN : Measurable N) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z : X → ℤ) (t : Time) :
    Values (insN N f z) (fun x => (f x).toNNReal) (fun _ => t) := by
  intro i y v
  unfold insN
  simp_rw [(insertAvoid _ (hg _) _ _ _ _ i y).1 (Or.inl le_rfl)]
  exact values_from hc hN hg hf t i y v

private lemma ins_fixed (hc : CutScoresMeas.{u}) (hN : Measurable N) (hg : ∀ x, good (N x))
    (hf : Measurable f) (hz : Measurable z) (s t : Time) :
    Values (insN N f z) (fun _ => s) (fun _ => t) := by
  intro i y v
  have hp : Measurable fun x => s < (f x).toNNReal ∧ (f x).toNNReal ≤ t :=
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const (clock_meas hf))).and
      (measurableSet_setOfPred.mp (measurableSet_le (clock_meas hf) measurable_const))
  let Z := fun x => {q | ∃ w a d : ℤ,
    passage (insN N f z x) edgeMarks s (f x).toNNReal i w = (a : WithBot ℤ) ∧
    passage (N x) edgeMarks (f x).toNNReal t w y = (d : WithBot ℤ) ∧ q = a + d}
  have hZ : ∀ q, Measurable fun x => q ∈ Z x := fun q =>
    Measurable.exists fun w => Measurable.exists fun a => Measurable.exists fun d =>
      (ins_to hc hN hg hf hz s i w a).and ((values_from hc hN hg hf t w y d).and measurable_const)
  refine select_value v hp (top_value (Z := Z) hZ v) (values_fixed hc hN hg s t i y v)
    (fun x hx => (insertValue _ (hg x) (z x) s _ hx.1 i y).2 t hx.2) ?_
  intro x hx
  apply (insertAvoid _ (hg x) (z x) _ s t i y).1
  rcases not_and_or.mp hx with h | h
  · exact Or.inl (not_lt.mp h)
  · exact Or.inr (not_le.mp h)

/-! ### The two rightmost winners -/

variable {n : X → Counts} {hor : Time} {l : Ordered.Offers} {τ : X → Time}

private lemma free_value (h0 : Values n (fun _ => 0) fun _ => hor) (i : ℤ) (v : WithBot ℤ) :
    Measurable fun x =>
      best (fun y => passage (n x) edgeMarks 0 hor y i) = v :=
  best_value (fun y v => h0 y i v) v

private lemma pval_eq (n : Counts) (s t : Time) (x y : ℤ) :
    pval n edgeMarks s t x y = real (passage n edgeMarks s t x y) := rfl

private lemma sMax_eq (n : Counts) (hor : Time) (i : ℤ) :
    sMax n edgeMarks hor i = real (best fun y => passage n edgeMarks 0 hor y i) :=
  best_eq _

private lemma posJ_value (h0 : Values n (fun _ => 0) fun _ => hor)
    (h1 : Values n (fun _ => 0) τ) (h2 : Values n τ fun _ => hor) (m : ℤ) :
    Measurable fun x => posJ (n x) edgeMarks hor l (τ x) = m := by
  refine sup_value (fun w => Measurable.exists fun y => ?_) m
  have h := disc (γ := WithBot ℤ × WithBot ℤ × WithBot ℤ)
    (F := fun x => (passage (n x) edgeMarks 0 (τ x) y w,
      passage (n x) edgeMarks (τ x) hor w l.j,
      best fun y => passage (n x) edgeMarks 0 hor y l.j))
    (fun v => by
      simp only [Prod.ext_iff]
      exact (h1 y w _).and ((h2 w l.j _).and (free_value h0 l.j _)))
    fun v => real v.1 + real v.2.1 = real v.2.2
  simpa only [mJBot, sMax_eq, pval_eq] using h

private lemma posA_value (h0 : Values n (fun _ => 0) fun _ => hor)
    (h1 : Values n (fun _ => 0) τ) (h2 : Values n τ fun _ => hor) (m : ℤ) :
    Measurable fun x => posA (n x) edgeMarks hor l (τ x) = m := by
  refine sup_value (fun w => Measurable.exists fun k => Measurable.exists fun y => ?_) m
  have h := disc (γ := WithBot ℤ × WithBot ℤ × (Fin l.size → WithBot ℤ))
    (F := fun x => (passage (n x) edgeMarks 0 (τ x) y w,
      passage (n x) edgeMarks (τ x) hor w (l.site k),
      fun i => best fun y => passage (n x) edgeMarks 0 hor y (l.site i)))
    (fun v => by
      simp only [Prod.ext_iff, funext_iff]
      exact (h1 y w _).and ((h2 w (l.site k) _).and
        (Measurable.forall fun i => free_value h0 (l.site i) _)))
    fun v => ((l.offer k : ℝ) : WithBot ℝ) + real v.1 + real v.2.1 =
      Finset.univ.sup fun i => ((l.offer i : ℝ) : WithBot ℝ) + real (v.2.2 i)
  simpa only [mABot, sMax_eq, pval_eq] using h

private lemma event_value (hc : CutScoresMeas.{u}) (hN : Measurable N)
    (hg : ∀ x, good (N x)) {o : X → Exchange.Cut} (ho : Measurable o) (hz : Measurable z)
    (hor : Time) (horReal : ℝ) (l : Ordered.Offers) :
    Measurable fun x => insEvent (N x) hor horReal l (o x) (z x) := by
  let f : X → ℝ := fun x => horReal - (o x).1
  have hf : Measurable f := measurable_const.sub ho.fst
  have hsite : ∀ k : ℤ, Measurable fun x => (o x).2 = k := fun k =>
    measurableSet_setOfPred.mp (ho.snd (measurableSet_singleton k))
  have hT := ins_fixed hc hN hg hf hz 0 hor
  have h1 := ins_to hc hN hg hf hz 0
  have h2 := ins_from hc hN hg hf z hor
  have hA : Measurable fun x => posA (insN N f z x) edgeMarks hor l
      (f x).toNNReal = (o x).2 := by
    have h := disc (F := fun x => (posA (insN N f z x) edgeMarks hor l
        (f x).toNNReal, (o x).2)) (fun v => by
      simp only [Prod.ext_iff]
      exact (posA_value hT h1 h2 _).and (hsite _)) fun v => v.1 = v.2
    exact h
  have hJ : Measurable fun x => posJ (insN N f z x) edgeMarks hor l
      (f x).toNNReal = (o x).2 + 1 := by
    have h := disc (F := fun x => (posJ (insN N f z x) edgeMarks hor l
        (f x).toNNReal, (o x).2)) (fun v => by
      simp only [Prod.ext_iff]
      exact (posJ_value hT h1 h2 _).and (hsite _)) fun v => v.1 = v.2 + 1
    exact h
  have hq : ∀ q : ℚ, Measurable fun x =>
      posA (insN N f z x) edgeMarks hor l (Real.toNNReal (q:ℝ)) =
        posJ (insN N f z x) edgeMarks hor l (Real.toNNReal (q:ℝ)) := by
    intro q
    have g1 := ins_fixed hc hN hg hf hz 0 (Real.toNNReal (q:ℝ))
    have g2 := ins_fixed hc hN hg hf hz (Real.toNNReal (q:ℝ)) hor
    have h := disc (F := fun x =>
        (posA (insN N f z x) edgeMarks hor l (Real.toNNReal (q:ℝ)),
        posJ (insN N f z x) edgeMarks hor l (Real.toNNReal (q:ℝ))))
      (fun v => by
        simp only [Prod.ext_iff]
        exact (posA_value hT g1 g2 _).and (posJ_value hT g1 g2 _)) fun v => v.1 = v.2
    exact h
  refine hA.and (hJ.and (Measurable.exists fun e => measurable_const.and
    (Measurable.forall fun q => Measurable.imp ?_ (measurable_const.imp (Measurable.imp ?_ (hq q))))))
  · exact measurableSet_setOfPred.mp (measurableSet_lt (hf.sub measurable_const) measurable_const)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const hf)

end InsertProof

theorem insertMeas (hc : CutScoresMeas.{u}) : InsertMeas.{u} := by
  intro X _ N S o z hN hS hg ho hz hor horReal l
  have h := InsertProof.event_value hc (X := S)
    (N := fun x => N x.1) (o := fun x => o x.1) (z := fun x => z x.1)
    (hN.comp measurable_subtypeVal) (fun x => hg _ x.2)
    (ho.comp measurable_subtypeVal) (hz.comp measurable_subtypeVal) hor horReal l
  have hi := hS.subtype_image (measurableSet_setOfPred.mpr h)
  convert hi using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end TetrominoDeposition.Bar
