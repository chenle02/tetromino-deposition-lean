/-
Le Chen. P:sh-chord A4a. Parent for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/ParentCopy, ClippedSlot, ClipBudget, ParentBudget, ShiftBudget,
ClipTranslationsClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Pairing

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (renewPiece recordScore childEffect freshEnergy slideRecord ramp_pull across
  averageSlide clippedChild excessMoments pairing parentTest rampMoment rampTail
  replacementDiff shifts clip_uniform slide_bound changedScore enlarge_clip sum_trim_price
  sum_clip_price insert_parent across_average flag_cost ramp_meas sub_times)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : Inputs μ ρ frames labels)

section ParentCopy

include hc in
lemma changed_law (hj : MeasurePreserving J P ρ) (he : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (T t s : Time) (w : ℝ) :
    IdentDistrib (changedScore D T t s w) (recordScore T w ∘ D) (P.prod P) P := by
  have hm := (refresh_mp hc t s).comp (hj.prod hj)
  have hh := ramp_pull hm (film_score_ae hc T w)
  refine IdentDistrib.trans ?_ (equal_projection hc hj he T w).symm
  refine (IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans hh
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  filter_upwards [hf.quasiMeasurePreserving.ae he,hg.quasiMeasurePreserving.ae he] with p hp hq
  exact congrArg (recordScore T w) (congrArg₂ (renewPiece t s) hp hq)

end ParentCopy

section ClippedSlot

include hc in
lemma RecordModel.slot_bounds (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (W L : ℕ)
    (hb : 0 ≤ B) (hd : 0 < D₀) (hr : 0 < R) (hπ : 0 < π)
    (he : excessMoments (P.prod P) (replacementDiff D Φ (t+(k:Time)*l) l) B R π D₀ S ∧
      freshEnergy P D Φ (t+(k:Time)*l) l ≤ D₀*π*B^2) :
    let U := childEffect P D Φ t s ((k:Time)*l) l
    let Z := clippedChild P D Φ t s ((k:Time)*l) l B
    let V := averageSlide Z (t+(k:Time)*l) l W L ∘ D
    let Z' := Z ∘ D
    MemLp Z' 2 P ∧ MemLp V 2 P ∧ (∀ᵐ ω ∂P, |Z' ω| ≤ 2*B ∧ |V ω| ≤ 2*B) ∧
    (∫ ω, (U ω-Z' ω)^2 ∂P) ≤ 8*D₀*R^(-(8000:ℝ))*S^2*π ∧
    (∫ ω, Z' ω^2 ∂P) ≤ (∫ ω, U ω^2 ∂P) ∧
    (∫ ω, U ω^2 ∂P) ≤ 8*D₀*π*B^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp.slot_small hc hl hk t hb W L
  obtain ⟨h₄,h₅,h₆⟩ := hp.center_bounds hc ((sub_times hk l).trans hl) hb he.1 he.2
  have h : D₀ ≤ 8*D₀ := by linarith
  exact ⟨h₁,h₂,h₃,h₄.trans (enlarge_clip hr hπ h _),h₅,
    h₆.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hπ.le) (sq_nonneg B))⟩

end ClippedSlot

section ClipBudget

include hc in
lemma RecordModel.clip_budget (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hb : 0 ≤ B) (hd : 0 < D₀)
    (hr : 0 < R) (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hx : (∫ ω, (Φ ∘ D) ω^2 ∂P) ≤ D₀*S^2*π)
    (he : ∀ i < j, ∀ k < n,
      excessMoments (P.prod P) (replacementDiff D Φ ((i:Time)*s+(k:Time)*l) l) B R π D₀ S ∧
      freshEnergy P D Φ ((i:Time)*s+(k:Time)*l) l ≤ D₀*π*B^2) :
    let U := fun i k : ℕ => childEffect P D Φ ((i:Time)*s) s ((k:Time)*l) l
    let Z := fun i k : ℕ => clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B
    across j n (fun i k => |pairing P (Φ ∘ D) (U i k)-pairing P (Φ ∘ D) (Z i k ∘ D)|) ≤
      8*D₀*R^(-(3999:ℝ))*S^2*π := by
  intro U Z
  apply sum_trim_price (U:=U) (Z:=fun i k => Z i k ∘ D) hr hd hπ hn hp.mem hx
  intro i hi k hk
  obtain ⟨hu,hf⟩ := he i hi k hk
  exact ⟨(hp.identity hc ((i:Time)*s) hl hk).1,(hp.slot hc hl hk ((i:Time)*s) B).mem,
    (hp.center_bounds hc ((sub_times hk l).trans hl) hb hu hf).1⟩

end ClipBudget

section ParentBudget

include hc in
lemma RecordModel.parent_budget
    (hp : RecordModel P ρ J D (rampTail b m z q ∘ recordScore T w) X)
    (hl : (n:Time)*l = s) (hh : H < z/q)
    (hb : 0 < B) (hs : B ≤ 2*S) (hd : 1 ≤ D₀)
    (hr : 0 < R) (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hx : rampMoment P ((rampTail b m z q ∘ recordScore T w) ∘ D) z q π D₀ S)
    (hg : ∀ i < j, (P.prod P).real {p |
      H < |replacementDiff D (recordScore T w) ((i:Time)*s) s p|} ≤ R^(-(10000:ℝ))*π)
    (W L : ℕ) :
    let Φ := rampTail b m z q ∘ recordScore T w
    let V := fun i k : ℕ => averageSlide
      (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B) ((i:Time)*s+(k:Time)*l) l W L ∘ D
    let I := fun i : ℕ => parentTest P D (recordScore T w) b m z q ((i:Time)*s) s ∘ D
    across j n (fun i k => |pairing P (Φ ∘ D) (V i k)-pairing P (Φ ∘ D) (I i * V i k)|) ≤
      8*D₀*R^(-(4999:ℝ))*S^2*π := by
  intro Φ V I
  rw [show -(4999:ℝ) = 1+(-5000:ℝ) by norm_num]
  apply sum_clip_price hr (by linarith : 0 < D₀) hπ hn
  intro i hi k hk
  have hy := changed_law hc hp.law hp.records T ((i:Time)*s) s w
  have hv : MemLp (V i k) 2 P := (hp.slot_small hc hl hk ((i:Time)*s) hb.le W L).2.1
  exact insert_parent hy hh hr hπ hd hb hs (hg i hi) hv (fun ω =>
    slide_bound (clip_uniform P D Φ _ _ _ _ hb.le) _ _ _ _ (D ω)) hx

end ParentBudget

section ShiftBudget

include hc in
lemma RecordModel.shift_mean_budget (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (B : ℝ) (W L : ℕ)
    (he : ∀ a ∈ shifts L, across j n (fun i k =>
      |pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s (a*(W:ℤ)) ∘ D))
          (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B ∘ D)|) ≤ C) :
    let Z := fun i k : ℕ => clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B
    let V := fun i k : ℕ => averageSlide (Z i k) ((i:Time)*s+(k:Time)*l) l W L ∘ D
    across j n (fun i k => |pairing P (Φ ∘ D) (Z i k ∘ D)-
      pairing P (Φ ∘ D) (V i k)|) ≤ C := by
  intro Z V
  let g := fun a : ℤ => fun i k : ℕ =>
    pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s (a*(W:ℤ)) ∘ D)) (Z i k ∘ D)
  apply across_average (g:=g) (L:=L) _ he
  exact fun i _ k hk => hp.average_error hc ((sub_times hk l).trans hl) ((i:Time)*s) B W L

end ShiftBudget

end MarkReplace.Counting

open MarkReplace MarkReplace.Counting

theorem markClipTranslations.{v} : MarkClipTranslations.{v} := by
  intro D₀ hD
  refine ⟨8*D₀,by linarith,?_⟩
  intro μ _ Ω _ P _ N M hc T s l j n _hT hj hn _ht hl b w m z q A R π S B H W L
    _hz _hq hA hR hπ _hS hB hB' hB'' hH D F G X Q t h Y hx hm hg he hy U Z V I
  have hd : 0 < D₀ := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨ρ,hρ,hc',J,hj',he'⟩ := build_model hc
  have hu := ((equal_projection hc' hj' he' T w).comp (ramp_meas b m z q)).memLp_snd hx.1
  have hp : RecordModel P ρ J D G (hu.toLp _) := ⟨hj',he',hu.coeFn_toLp⟩
  have hs : ∀ a ∈ shifts L, across j n (fun i k =>
      |pairing P (X-Y i a) (Z i k ∘ D)|) ≤ 8*D₀*A^(-(290:ℝ))*S^2*π :=
    fun a ha => hp.shift_bound hc' hl hB.le hA hd hπ hB'' (a*(W:ℤ))
      (fun i hi k hk => (he i hi k hk).2) (hy a ha)
  refine ⟨fun i hi k hk => hp.slot_bounds hc' hl hk W L hB.le hd hr hπ (he i hi k hk),
    hp.clip_budget hc' hl hB.le hd hr hπ hR hx.2.2.2 he,?_,
    hp.shift_mean_budget hc' hl B W L hs,?_,
    hp.parent_budget hc' hl hH hB hB' hD hr hπ hR hx hg W L⟩
  · exact fun a ha => ⟨hs a ha,fun i _ k hk => hp.inverse_pair hc'
      ((sub_times hk l).trans hl) (t i) B (a*(W:ℤ))⟩
  intro i hi
  exact flag_cost (changed_law hc' hj' he' T (t i) s w) hH hD hr hπ hm (hg i hi)

end TetrominoDeposition.Sh.Link
