/- Le Chen. T:independence. Transfer from the extended clocks to any given space. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Paths
public import TetrominoDeposition.Later.Basic.Independence.Poisson

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

universe u

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → SiteCounts L} {G : S → ℕ → Mark}

/-- Complete a given ring of clocks by independent outside clocks and
give the resulting line a fresh array of marks. -/
lemma extension (μ : Measure Mark) [IsProbabilityMeasure μ] (hn : RingClocks P N) :
    ∃ (T : Type u) (_ : MeasurableSpace T) (Q : Measure T), IsProbabilityMeasure Q ∧
      ∃ (R : T → Counts) (B : T → Marks), Inputs μ Q R B ∧ HasLaw (sites L ∘ R) (P.map N) Q := by
  obtain ⟨T, _, Q, _, R, _, hr⟩ := inputs_exist.{0} μ
  let M : Measure Marks := Measure.infinitePi fun _ => μ
  have hw := clocks_added hn hr.1
  have h₁ : MeasurePreserving Prod.fst ((P.prod Q).prod M) (P.prod Q) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd ((P.prod Q).prod M) M := measurePreserving_snd
  have hb : RingMarks μ ((P.prod Q).prod M) (fun ω : (S × T) × Marks => ω.2) :=
    ⟨pull_indep h₂ (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)),
      fun i => ((eval_preserving μ i).comp h₂).hasLaw⟩
  refine ⟨(S × T) × Marks, _, (P.prod Q).prod M, inferInstance,
    (fun ω : S × T => addClocks (N ω.1) (R ω.2)) ∘ Prod.fst, Prod.snd,
    ⟨pull_clocks hw h₁, measurable_snd, indepFun_prod hw.1 measurable_id, hb.1, hb.2⟩, ?_⟩
  have ln : HasLaw N (P.map N) P := hasLaw_map hn.1.aemeasurable
  simpa only [Function.comp_def,sites_addClocks] using
    ln.comp ((measurePreserving_fst (μ := P) (ν := Q)).comp h₁).hasLaw

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]
  {R : T → Counts} {B : T → Marks}

omit [NeZero L] in
lemma pair_law (hn : RingClocks P N) (hg : RingMarks μ P G) (hi : IndepFun N G P)
    (hl : HasLaw (sites L ∘ R) (P.map N) Q)
    {W : T → ℕ → Mark} (hw : RingMarks μ Q W) (hw' : IndepFun R W Q) :
    IdentDistrib (fun ω => (sites L (R ω),W ω)) (fun ω => (N ω,G ω)) Q P :=
  ((hw'.comp (sites_meas L) measurable_id).hasLaw_prod hl hw.joint_law).identDistrib
    (hi.hasLaw_prod (hasLaw_map hn.1.aemeasurable) hg.joint_law)

omit [IsProbabilityMeasure Q] in
lemma transfer_paths {X : ZMod L → T → Time → ℝ} {Y : ZMod L → S → Time → ℝ}
    (hid : IdentDistrib (fun ω x => X x ω) (fun ω x => Y x ω) Q P)
    (hx : iIndepFun X Q) : iIndepFun Y P := by
  have hl (x) : IdentDistrib (X x) (Y x) Q P := hid.comp (measurable_pi_apply x)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun x => (hl x).aemeasurable_snd), ← hid.map_eq,
    hx.map_fun_eq_pi_map (fun x => (hl x).aemeasurable_fst)]
  exact congrArg Measure.pi (funext fun x => (hl x).map_eq)

lemma quiet (ha : Admissible L μ) (hn : RingClocks P N) (hg : RingMarks μ P G)
    (hi : IndepFun N G P) (h : Inputs μ Q R B) (hl : HasLaw (sites L ∘ R) (P.map N) Q)
    (hp : interactionMass μ = 0) :
    iIndepFun (fun x ω t => rankedProfile t (N ω,G ω) x) P := by
  obtain ⟨W,hw,hw',hx⟩ := separate ha h hp
  have hm : Measurable (fun p : SiteCounts L × (ℕ → Mark) =>
      fun x t => rankedProfile t p x) :=
    Measurable.of_eval fun x => Measurable.of_eval fun t =>
      (measurable_pi_apply x).comp (rankedProfile_meas t)
  exact transfer_paths ((pair_law hn hg hi hl hw hw').comp hm) hx

lemma right (ha : Admissible L μ) (hn : RingClocks P N) (hg : RingMarks μ P G)
    (hi : IndepFun N G P) (h : Inputs μ Q R B) (hl : HasLaw (sites L ∘ R) (P.map N) Q)
    (hp : 0 < interactionMass μ) (x : ZMod L) (t : Time) (ht : 0 < t) :
    ¬ IndepFun (fun ω => rankedProfile t (N ω,G ω) x)
      (fun ω => rankedProfile t (N ω,G ω) (x+1)) P := by
  have hw : RingMarks μ Q (fun ω (k : ℕ) => B ω (0,k)) :=
    ⟨h.2.2.2.1.precomp (g := fun k : ℕ => ((0 : ℤ), k)) (fun _ _ e => (Prod.mk.inj e).2),
      fun k => h.2.2.2.2 (0,k)⟩
  have hw' : IndepFun R (fun ω (k : ℕ) => B ω (0,k)) Q :=
    h.2.2.1.comp measurable_id (Measurable.of_eval fun k : ℕ => measurable_pi_apply ((0 : ℤ),k))
  have hd := (pair_law hn hg hi hl hw hw').symm.comp (rankedProfile_meas t)
  obtain ⟨_,_,mk,_,_,hz,hk,hk'⟩ := clock_law ha h
  intro hind
  apply dependent ha hz (hk.comp (measurable_pi_apply t) measurable_id)
    mk.eval (hk' t).1 (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) ht) hp x
  exact indepFun_of_identDistrib_pair hind
    (hd.comp ((measurable_pi_apply x).prodMk (measurable_pi_apply (x+1))))

lemma clocks (ha : Admissible L μ) (hn : RingClocks P N) (hg : RingMarks μ P G)
    (hi : IndepFun N G P) :
    let H := fun x ω t => rankedProfile t (N ω,G ω) x
    (iIndepFun H P ↔ interactionMass μ = 0) ∧
    (0 < interactionMass μ → ∀ x z : ZMod L, z = x + 1 ∨ z = x - 1 →
      ∀ t : Time, 0 < t → ¬ IndepFun (fun ω => H x ω t) (fun ω => H z ω t) P) := by
  obtain ⟨T,_,Q,_,R,B,h,hl⟩ := extension μ hn
  refine ⟨⟨fun hind => ?_, quiet ha hn hg hi h hl⟩, ?_⟩
  · let _ : Fact (1 < L) := ⟨by have := ha.1; omega⟩
    by_contra e
    have hp : 0 < interactionMass μ := lt_of_le_of_ne measureReal_nonneg (Ne.symm e)
    exact right ha hn hg hi h hl hp 0 1 one_pos
      ((hind.indepFun (show (0 : ZMod L) ≠ 0 + 1 by simp)).comp
        (measurable_pi_apply 1) (measurable_pi_apply 1))
  · rintro hp x z (rfl|rfl) t ht
    · exact right ha hn hg hi h hl hp x t ht
    · intro he
      apply right ha hn hg hi h hl hp (x-1) t ht
      simpa only [sub_add_cancel] using he.symm

end TetrominoDeposition.Later.Basic.Columns
