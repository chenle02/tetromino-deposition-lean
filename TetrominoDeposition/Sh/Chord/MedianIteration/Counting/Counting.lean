/-
Le Chen. P:sh-chord A4a. Counting for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/FreshTransport, EffectTransport, CountTransport, CountCost, ChildCountClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Transport

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (renewPiece recordScore pieceEnergy childEffect childEnergy freshEnergy
  calibrated_price ramp_pull sub_times)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : Inputs μ ρ frames labels)

section FreshTransport

lemma RecordModel.fresh (hp : RecordModel P ρ J D B X) (t s : Time) :
    freshEnergy P D B t s = 2*pieceLoss hc t s X := by
  have hj := hp.law.prod hp.law
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have he : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film =>
      (X p.1-X (alternate t s p))^2) (ρ.prod ρ) :=
    (((Lp.memLp X).comp_measurePreserving he).sub
      (alternate_mem hc t s (Lp.memLp X))).integrable_sq
  refine Eq.trans ?_ ((ramp_pull hj hi.aemeasurable).integral_eq.trans (double_loss hc t s X))
  apply integral_congr_ae
  have hh := hp.pull_pair (refresh_mp hc t s) (K:=renewPiece t s) (renew_tape t s)
  filter_upwards [hf.quasiMeasurePreserving.ae hp.original,hh] with p hx hy
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hx hy)

include hc in
lemma RecordModel.fresh_sum (hp : RecordModel P ρ J D B X) (s : Time) (j : ℕ) :
    2*pieceEnergy P D B s j = ∑ i ∈ Finset.range j, freshEnergy P D B ((i:Time)*s) s := by
  rw [hp.full_loss hc,fineLoss,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_add,hp.fresh hc]

end FreshTransport

section EffectTransport

lemma RecordModel.effect (hp : RecordModel P ρ J D B X)
    (t : Time) (hl : (n:Time)*l = s) (hk : k < n) :
    childEffect P D B t s ((k:Time)*l) l =ᵐ[P]
      ⇑(oneEffect hc t ((k:Time)*l) l (((n-(k+1):ℕ):Time)*l) X) ∘ J := by
  rw [← hl,← sub_times hk l]
  exact hp.child hc _ _ _ _

include hc in
lemma RecordModel.identity (hp : RecordModel P ρ J D B X)
    (t : Time) (hl : (n:Time)*l = s) (hk : k < n) :
    let U := childEffect P D B t s ((k:Time)*l) l
    MemLp U 2 P ∧ (∫ ω, U ω^2 ∂P) = ∫ ω, B (D ω)*U ω ∂P := by
  intro U
  have hu := hp.effect hc t hl hk
  exact ⟨(memLp_congr_ae hu).mpr ((Lp.memLp _).comp_measurePreserving hp.law),
    (transfer_sq hp.law hu).trans ((oneEffect_pair hc _ _ _ _ _).trans
      (transfer_inner hp.law hp.original hu).symm)⟩

lemma RecordModel.child_sum (hp : RecordModel P ρ J D B X)
    (hl : (n:Time)*l = s) (j : ℕ) :
    childEnergy P D B s l j n =
      ∑ i ∈ Finset.range j, soloLoss hc ((i:Time)*s) l n X := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  exact transfer_sq hp.law (hp.effect hc ((i:Time)*s) hl (Finset.mem_range.mp hk))

end EffectTransport

section CountTransport

include hc in
lemma RecordModel.count (hp : RecordModel P ρ J D B X)
    (hl : (n:Time)*l = s) (j : ℕ) :
    2*pieceEnergy P D B s j ≤ pieceEnergy P D B l (j*n)+childEnergy P D B s l j n := by
  rw [hp.full_loss hc,hp.full_loss hc,hp.child_sum hc hl]
  exact count_group hc hl j X

include hc in
lemma RecordModel.initial {Φ : ℝ → ℝ}
    (hp : RecordModel P ρ J D (Φ ∘ recordScore T w) X)
    (ht : (j:Time)*s = T) :
    variance ((Φ ∘ recordScore T w) ∘ D) P ≤ pieceEnergy P D (Φ ∘ recordScore T w) s j := by
  have he : ⇑X =ᵐ[ρ] Φ ∘ filmScore T w := hp.value
  rw [hp.score_law.variance_eq,terminal_cost hc he,hp.full_loss hc,← ht]
  exact count_fine hc _ _ _ _

end CountTransport

section CountCost

include hc in
lemma RecordModel.upper (hp : RecordModel P ρ J D B X)
    (hC : 0 ≤ C) (hπ : 0 ≤ π)
    (he : ∀ i < j, freshEnergy P D B ((i:Time)*s) s ≤ C*π*(A^2*Y)^2) :
    pieceEnergy P D B s j ≤ (j:ℝ)*C*π*(A^2*Y)^2 := by
  have hi := Finset.sum_le_sum (s:=Finset.range j)
    (fun i hi => he i (Finset.mem_range.mp hi))
  rw [← hp.fresh_sum hc,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hi
  linarith only [hi,show 0 ≤ (j:ℝ)*C*π*(A^2*Y)^2 by positivity]

end CountCost

end MarkReplace.Counting

open MarkReplace MarkReplace.Counting

theorem markChildCount.{v} : MarkChildCount.{v} := by
  intro μ _ Ω _ P _ N M hc T hT w Φ hΦ D G hg s j _hj ht R
  obtain ⟨ρ,hρ,hr,J,hj,hd⟩ := build_model hc
  have he := (equal_projection hr hj hd T w).comp hΦ
  have h := he.memLp_snd hg
  let X := h.toLp _
  have hp : RecordModel P ρ J D G X := ⟨hj,hd,h.coeFn_toLp⟩
  refine ⟨hp.initial hr ht,hp.fresh_sum hr s j,?_,?_⟩
  · intro l n _hn hl
    exact ⟨hp.count hr hl j,fun i _ k hk => hp.identity hr ((i:Time)*s) hl hk⟩
  intro C π A Y S hC hπ hY hY' hu
  exact ⟨hp.upper hr hC hπ hu,calibrated_price hT ht hC hπ hY hY' A⟩

end TetrominoDeposition.Sh.Link
