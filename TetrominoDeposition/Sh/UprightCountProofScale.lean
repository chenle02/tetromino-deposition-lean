/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Packing after a successful draw and the
effect on the other centres. Adapted from
Shells.Count.{Bound,PackNear,PackProof,ScaleLocal,ScaleEffect,ScaleBound}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofDraw
public import TetrominoDeposition.Sh.UprightCountProofMove
public import TetrominoDeposition.Sh.UprightCountProofEvidence
public import TetrominoDeposition.Shells.Count.PackProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room Outside Overlaps packCount pack_rectangle tally_le)

section

open Variables (Scales)

/-- Use an arbitrary independent variable for the additional data.
The measurable path event is chosen before the finite family. -/
def FixedUniform.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (v r B W C : ℝ) (p D : ℕ)
    (K : ℝ≥0∞) (G : Centre → Set AxisZ) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (N : ℝ) (b : AxisZ × Y → Rewards), MeasurableRewards b →
    ∃ E : Centre → Set (AxisZ × Y), ReadsEvidence v N r B W C b E ∧
      ∀ (I : Type) [Fintype I] (z : I → Centre), Packed N r W D z → Exterior r W z b →
        (∀ᵐ w ∂P.prod ν, Reached N (f w.1) (b (f w.1,w.2))) →
        Moment (μ.prod ν) r W p K G E z

/-- Choose the test independently of packing, additional data,
problems, horizon and family. The bound and threshold can use D. -/
def FixedEstimate.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ C : ℝ, 10 ≤ C → ∀ p : ℕ, 0 < p → ∀ ξ : ℝ, 0 < ξ →
    ∃ G : ℝ → Centre → Set AxisZ, ∀ D : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ᶠ r : ℝ in atTop, Tests μ r (S.W r) ξ (G r) ∧
        FixedUniform.{u} P f μ v r (S.B r) (S.W r) C p D K (G r)

end

section

variable {N r B W C : ℝ} {X : AxisZ} {b : Rewards} {a a' : Centre}

private lemma pack_window {i : ℤ} {x w : ℝ} (hi : i ∈ siteWindow x w) :
    -w ≤ (i:ℝ)-x ∧ (i:ℝ)-x ≤ w :=
  abs_le.mp (show |(i:ℝ)-x| ≤ w from hi)

private lemma after_lag (h : AfterTest N r B W C a X b)
    (h' : AfterTest N r B W C a' X b) : a.1 - a'.1 ≤ 3*r := by
  obtain ⟨p,hp,hq⟩ := h.1
  apply le_of_not_gt
  intro ht
  exact h'.2.1 ⟨p,fun c hc => hp c (by linarith),fun j => (hq j).1⟩

lemma after_near (hr : 0 < r) (h : AfterTest N r B W C a X b)
    (h' : AfterTest N r B W C a' X b) :
    |a.1-a'.1| ≤ 3*r ∧ |a.2-a'.2| ≤ (C+4)*W := by
  have hl := after_lag h h'
  have hr' := after_lag h' h
  refine ⟨abs_sub_le_iff.mpr ⟨hl,hr'⟩,?_⟩
  obtain ⟨p,_,hp⟩ := h.1
  obtain ⟨c,hc,⟨ht,hv⟩,hz⟩ := h'.2.2 false _ (hp false).1
  have hi : time c ∈ Icc (a.1-8*r) (a.1+8*r) := ⟨by linarith,by linarith⟩
  obtain ⟨hx,hy⟩ := pack_window ((hp false).2 c hc hi)
  obtain ⟨hx',hy'⟩ := pack_window hz
  rw [abs_le]
  constructor <;> linarith

end

section

variable {I : Type} [Fintype I] {N r B W C : ℝ} {D : ℕ} {z : I → Centre}
  {Y : Type*}

open scoped Classical

lemma after_sum (_hC : 10 ≤ C) (hr : 0 < r) (hW : 2 ≤ W) (hp : Packed N r W D z)
    (X : AxisZ) (b : Rewards) {w : AxisZ × Y} {F : Centre → Set (AxisZ × Y)}
    (hf : ∀ i, w ∈ F (z i) → AfterTest N r B W C (z i) X b) :
    (∑ i, (F (z i)).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ (packCount C D : ℝ≥0∞) := by
  simp only [Set.indicator,Finset.sum_boole]
  apply Nat.cast_le.mpr
  let J := Finset.univ.filter fun i => w ∈ F (z i)
  change J.card ≤ _
  rcases J.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  exact pack_rectangle hr hW hp J (z j) fun i hi =>
    after_near hr (hf i (Finset.mem_filter.mp hi).2) (hf j (Finset.mem_filter.mp hj).2)

end

section

universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {b L h : ℝ} {X X' : AxisZ} {a a' : Centre}

lemma scale_room (hr : 0 < r) (hp : Packed N r W D z) (j : I) : Room N r (z j) :=
  ⟨hr,(hp.1 j).1,(hp.1 j).2⟩

lemma scale_off (g : Good v r B W C a b L h X X') (hr : 0 < r)
    {t : ℝ} {m : Tag} (ho : ¬ InBox r W a t m.1) :
    Launch X t m ↔ Launch X' t m := by
  refine ⟨g.mono _ _,fun ht => ?_⟩
  by_contra hn
  obtain ⟨⟨hl,hu⟩,hm⟩ := g.extra _ _ ht hn
  apply ho
  exact ⟨⟨hl.le,by linarith only [hr,g.span,hu]⟩,
    le_trans (show |(m.1 : ℝ)-a.2| ≤ W from hm) (by linarith only [g.width])⟩

omit [Fintype I] in
lemma scale_outside (g : Good v r B W C (z i) b L h X X') (hr : 0 < r) :
    Outside r W z X X' :=
  fun _ _ h => scale_off g hr (h i)

lemma scale_preserve {μ : Measure AxisZ} (hg : Tests μ r W ξ G')
    (g : Good v r B W C a b L h X X') (hr : 0 < r)
    (ho : ¬ Overlaps r W a' a) (hm : X ∈ G' a') : X' ∈ G' a' := by
  have he := (hg a').2.1 X X' g.old g.new (fun t ht m hs =>
    scale_off g hr (fun h => ho ⟨t,m.1,⟨ht,hs⟩,h⟩))
  exact Eq.mp he hm

def ScaleMove (v r B W C K : ℝ) : Prop :=
  ∀ {N : ℝ} {z : Centre} {X Y : AxisZ} {b L h : ℝ} {a : Rewards},
    Good v r B W C z b L h X Y → Room N r z → L ≤ K*B → Reached N Y a →
    Evidence v N r B W C z X a → AfterTest N r B W C z Y a ∧
      ∀ z', Room N r z' → Evidence v N r B W C z' X a → Evidence v N r B W (K+6*C) z' Y a

end

section

universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {Y : Type u} [MeasurableSpace Y] {a : AxisZ × Y → Rewards}
  {H : Set (AxisZ × Y)} {μ : Measure AxisZ}

def ScaleAfter (N r B W C : ℝ) (a : AxisZ × Y → Rewards) (F : Centre → Set (AxisZ × Y)) :=
  ∀ z, MeasurableSet (F z) ∧ ∀ w, RegularAxis w.1 →
    (w ∈ F z ↔ AfterTest N r B W C z w.1 (a w))

lemma scale_effect {E E' F : Centre → Set (AxisZ × Y)}
    {b L h : ℝ} {X X' : AxisZ} {y : Y}
    (hC : 10 ≤ C) (hr : 0 < r) (hw : 2 ≤ W) (move : ScaleMove v r B W C K)
    (hp : Packed N r W D z) (ha : Exterior r W z a)
    (hH : Exterior r W z (fun w => w ∈ H))
    (hg : Tests μ r W ξ G') (hsub : ∀ c, G c ⊆ G' c)
    (he : ReadsEvidence v N r B W C a E) (he' : ReadsEvidence v N r B W (K+6*C) a E')
    (hf : ScaleAfter N r B W C a F)
    (g : Good v r B W C (z i) b L h X X') (hl : L ≤ K*B)
    (hm : (X,y) ∈ H ∩ (E (z i) ∩ Prod.fst ⁻¹' G (z i)))
    (ht : Reached N X' (a (X',y))) :
    (X',y) ∈ H ∩ F (z i) ∧
    tally G E z (X,y) ≤ tally G' E' z (X',y) + packCount C D := by
  have ho := scale_outside (z := z) (i := i) g hr
  have hb := ha X X' g.old g.new ho y
  have hh := hH X X' g.old g.new ho y
  have hin : Evidence v N r B W C (z i) X (a (X',y)) := by
    rw [← hb]
    exact ((he (z i)).2 (X,y) g.old).mp hm.2.1
  obtain ⟨h₀,h₁⟩ := move (N := N) (a := a (X',y)) g (scale_room hr hp i) hl ht hin
  refine ⟨⟨Eq.mp hh hm.1,((hf (z i)).2 (X',y) g.new).mpr h₀⟩,
    tally_le (w := (X,y)) (w' := (X',y)) (E := E) (E' := E') (G := G) (G' := G') hC hr hw hp i ?_⟩
  intro j hj hmem
  refine ⟨((he' (z j)).2 (X',y) g.new).mpr (h₁ (z j) (scale_room hr hp j) ?_),
    scale_preserve hg g hr hj (hsub (z j) hmem.2)⟩
  rw [← hb]
  exact ((he (z j)).2 (X,y) g.old).mp hmem.1

end

section

universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {Ω Y : Type u} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → AxisZ} {μ : Measure AxisZ}
  {ν : Measure Y} [IsProbabilityMeasure ν] {a : AxisZ × Y → Rewards}
  {E E' F : Centre → Set (AxisZ × Y)}

lemma scale_after_bound (ho : Insertion.Original P f μ)
    (hC : 10 ≤ C) (hr : 0 < r) (hw : 2 ≤ W) (hp : Packed N r W D z)
    (hf : ScaleAfter N r B W C a F) :
    ∀ᵐ w ∂μ.prod ν, (∑ j, (F (z j)).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ packCount C D := by
  have hm : Measurable (fun w => ∑ j, (F (z j)).indicator (fun _ => (1:ℝ≥0∞)) w) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hf _).1
  have h := ho.pres.prod (MeasurePreserving.id ν)
  rw [← h.map_eq]
  refine (ae_map_iff h.measurable.aemeasurable
    (measurableSet_le hm measurable_const)).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.regular] with w hx
  exact after_sum hC hr hw hp (f w.1) (a (f w.1,w.2))
    (w := (f w.1,w.2)) (F := F) (fun j => ((hf (z j)).2 _ hx).mp)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma scale_attained {T : Set (AxisZ × Y)} (ho : Insertion.Original P f μ)
    (ht : ∀ w, RegularAxis w.1 → (w ∈ T ↔ Reached N w.1 (a w)))
    (h : ∀ᵐ w ∂P.prod ν, Reached N (f w.1) (a (f w.1,w.2))) :
    ∀ᵐ w ∂P.prod ν, (f w.1,w.2) ∈ T := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.regular,h] with w hx hw
  exact (ht _ hx).mpr hw

end

end TetrominoDeposition.Sh.Upright.Counting
