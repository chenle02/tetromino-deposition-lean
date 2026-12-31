/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. A short winner in the connection range.
Book, Chapter 20. Adapted from Sh/Scales/PathNear.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathField

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T p τ : Time} {v B h C c z w D : ℝ}

/-- Place the interval of duration p at the end of the fixed horizon. The
upper tail penalizes its input offset, while the lower tail pays for the
winning score. Neither bound depends on p. -/
lemma nearby_bound (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hB : 0 < B) (hh : 0 < h) (hz : 1 ≤ z)
    (hp : p ≤ T) (hw : 4 * z * (B / h) ≤ w) :
    P.real (field N ⁻¹' (nearby p w (p * v - z * B))ᶜ) ≤ 2 * (C * Real.exp (-(c * z))) := by
  let X := fun ω => later (T-p) (field N ω)
  let D : Set AnchorField := {Y | z * B < p * v - flat p 0 Y}
  let S := {ω | Upright.Scale.Excess (N ω) T {0} v B h z}
  have hlaw := (fields I H).2.2.1 (T-p)
  have hl : P.real (X ⁻¹' D) ≤ C * Real.exp (-(c * z)) := by
    have mD : MeasurableSet D :=
      measurableSet_lt measurable_const (measurable_const.sub (flat_m _ _))
    rw [show P.real (X ⁻¹' D) = _ from eq_law hlaw mD]
    exact (ht Ω P N H z hz).2 p hp
  have hu : P.real S ≤ C * Real.exp (-(c * z)) := by
    apply (ht Ω P N H z hz).1
    rintro i rfl j rfl
    simpa using (div_pos hB hh).le
  rw [← eq_law hlaw (nearby_m _ _ _).compl, two_mul]
  refine le_trans (mono_ae ?_) ((measureReal_union_le (X ⁻¹' D) S).trans (add_le_add hl hu))
  filter_upwards [(fields I H).1] with ω hn hω
  by_contra hf
  have hd : ω ∉ X ⁻¹' D := fun h' => hf (.inl h')
  have hs : ω ∉ S := fun h' => hf (.inr h')
  have he : flat p 0 (X ω) = run (3/4) (N ω) full (T-p) 0 T 0 := by
    simpa only [X,flat,field,later,anchorField,moveWindow,initialWindow,
      add_zero,tsub_add_cancel_of_le hp,zero_mul,sub_zero,Pi.zero_def] using
      (incoming (ρ := 3/4) hn full 0 (moveWindow (T-p) (initialWindow p)) 0).symm
  obtain ⟨x,a,ha,he'⟩ := (run_best (3/4) full hn (show T-p ≤ T from tsub_le_self) 0 0).2
  rw [Pi.zero_apply,zero_add] at he'
  change ¬ z * B < (p : ℝ) * v - flat p 0 (X ω) at hd
  rw [he,he'] at hd
  have hx : a - (p : ℝ) * v + h / 2 * |(x : ℝ)| ≤ z * B := by
    by_contra! hbad
    exact hs ⟨p,hp,0,rfl,x,a,ha,by simpa using hbad⟩
  have hmem : x ∈ box w := by
    refine box_mem.mpr (le_trans ?_ hw)
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith
  apply hω
  refine mem_iUnion.mpr ⟨⟨x,hmem⟩,(hit_iff hn (T-p) p x 0 _).mpr ?_⟩
  rw [tsub_add_cancel_of_le hp,ha,WithBot.coe_le_coe]
  linarith

lemma missing_bound (I : AnchorLayer.{u}) (H : Clocks P N) (hc : Connect.{u} v τ D w C)
    (x : box w) :
    P.real (field N ⁻¹' (hit τ 0 x.val (τ * v - C * D))ᶜ) ≤ 1 / 4 := by
  let A := hit τ (-x.val) 0 (τ * v - C * D)
  have hshift : field N ⁻¹' (hit τ 0 x.val (τ * v - C * D))ᶜ =
      (fun ω => shift x.val (field N ω)) ⁻¹' Aᶜ := by
    ext ω
    simp [A,hit,shift]
  rw [hshift,eq_law ((fields I H).2.1 x.val) (hit_m _ _ _ _).compl]
  refine le_trans (mono_ae ?_) (hc Ω P N H (-x.val) (by simpa using box_mem.mp x.property))
  filter_upwards [(fields I H).1] with ω hn hω
  exact lt_of_not_ge fun h' => hω ((hit_zero hn _ _ _ _).mpr h')

def bridge (τ p : Time) (w a b : ℝ) : Set AnchorField :=
  ⋃ x : box w, hit τ 0 x.val a ∩ later τ ⁻¹' hit p x.val 0 b

lemma bridge_m (τ p : Time) (w a b : ℝ) : MeasurableSet (bridge τ p w a b) := by
  have m : Measurable (later τ) := by unfold later; fun_prop
  exact MeasurableSet.iUnion fun _ => (hit_m _ _ _ _).inter ((hit_m _ _ _ _).preimage m)

lemma bridge_bound (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hB : 0 < B) (hh : 0 < h) (hz : 1 ≤ z)
    (hz' : C * Real.exp (-(c * z)) ≤ 1 / 8) (hp : p ≤ T) (hw : 4 * z * (B / h) ≤ w)
    (hc : Connect.{u} v τ D w C) :
    P.real (field N ⁻¹' (bridge τ p w (τ * v - C * D) (p * v - z * B))ᶜ) ≤ 1 / 2 := by
  let a := (τ : ℝ) * v - C * D
  let b := (p : ℝ) * v - z * B
  let Y := fun ω => later τ (field N ω)
  let Z := fun ω => past τ (field N ω)
  let A (x : box w) := Y ⁻¹' hit p x.val 0 b
  let E (x : box w) : Set (Past τ) :=
    {X | max 0 a ≤ (X x.val ⟨initialWindow τ, le_rfl⟩).1 (0-x.val)}ᶜ
  let R := field N ⁻¹' (bridge τ p w a b)ᶜ
  have hy := (fields I H).2.2.1 τ
  have hU : P.real (⋃ x, A x)ᶜ ≤ 1 / 4 := by
    have e : (⋃ x, A x)ᶜ = Y ⁻¹' (nearby p w b)ᶜ := by
      rw [preimage_compl,nearby,preimage_iUnion]
    rw [e,show P.real (Y ⁻¹' (nearby p w b)ᶜ) = _ from eq_law hy (nearby_m _ _ _).compl]
    exact (nearby_bound I H ht hB hh hz hp hw).trans (by linarith)
  have hR : P.real ((⋃ x, A x) ∩ R) ≤ 1 / 4 * P.real (⋃ x, A x) := by
    refine scan (Y := fun _ : box w => AnchorField) (Z := fun _ => Past τ)
      (fun _ => Y) (fun _ => Z) (fun _ => ((fields I H).2.2.2 τ).symm) A
      (fun _ => hy.aemeasurable_fst.nullMeasurableSet_preimage (hit_m _ _ _ _))
      (fun _ _ _ => ⟨_,hit_m _ _ _ _,rfl⟩) E ?_ (fun x => missing_bound I H hc x) ?_
    · intro x
      exact (measurableSet_le measurable_const (by fun_prop)).compl
    · intro x
      exact Eventually.of_forall fun _ hx hr h' => hr (mem_iUnion.mpr ⟨x,h',hx⟩)
  have hsub : R ⊆ (⋃ x, A x)ᶜ ∪ ((⋃ x, A x) ∩ R) :=
    fun _ hr => or_iff_not_imp_left.mpr fun hh' => ⟨not_not.mp hh',hr⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [hU,hR,show P.real (⋃ x, A x) ≤ 1 from measureReal_le_one]

end TetrominoDeposition.Sh.UprightScales.Path
