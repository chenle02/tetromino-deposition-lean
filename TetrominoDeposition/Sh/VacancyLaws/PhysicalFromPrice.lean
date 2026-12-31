/- Le Chen. X1b. The two-anchor column and the quarter factor, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.PriceMax
public import TetrominoDeposition.Sh.Columns

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory ProbabilityTheory Exchange
open scoped ENNReal NNReal
namespace Prices
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {n : Counts}

lemma separated_pair {i : ℤ} (hi : 2 ≤ i) : Separated (pair 0) (pair i) := by
  intro k l
  have hk : k.val < 2 := k.isLt
  simp only [pair]
  omega

lemma pair_value (hn : good n) (T : Time) (i : ℤ) :
    maximum n T (pair i) = column n T i / 2 := by
  have hcol := (flatColumns n hn T i).1
  have hflat (x : ℤ) : xi 1 n T 0 x = Bound.flat n T x := by
    have h := (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full x ⟨(0,T),bot_le⟩ 0).1
    simpa only [zero_mul,sub_zero,xi,Bound.flat] using h
  have h : column n T i / 2 = max (Bound.flat n T (i-1)) (Bound.flat n T i) := by
    rw [column,hcol,hflat,hflat]
    ring
  rw [h,evaluate hn]
  change (⨆ k : Fin 2, (0:ℝ) + Bound.flat n T (i-1 + (k.val:ℤ))) = _
  simp only [zero_add]
  apply le_antisymm
  · apply ciSup_le
    intro k
    rcases show k.val = 0 ∨ k.val = 1 by omega with e|e
    · simp [e]
    simp [e]
  apply max_le
  · apply le_ciSup_of_le (finite_range _).bddAbove (0 : Fin 2)
    simp
  apply le_ciSup_of_le (finite_range _).bddAbove (1 : Fin 2)
  simp

lemma pair_diff (hn : good n) (T : Time) (i : ℤ) :
    delta n T (pair 0) (pair i) = gap n T i / 2 := by
  rw [delta,pair_value hn,pair_value hn,gap,sub_div]

lemma shifted_pair (Z : AnchorField) (T : Time) (i : ℤ) :
    eval T (pair (i+1)) (shift (-1) Z) = eval T (pair i) Z := by
  unfold eval
  simp only [pair,shift]
  apply iSup_congr
  intro k
  rw [show (i + 1 - 1 + (k.val:ℤ)) + (-1) = i - 1 + k.val by omega]

lemma shifted_gap (hq : AnchorLayer.{u}) (hN : Clocks P N) (T : Time) (i : ℤ) :
    IdentDistrib (fun ω => delta (N ω) T (left (pair 0)) (pair i))
      (fun ω => gap (N ω) T (i+1) / 2) P P := by
  apply shift_law hq hN ((eval_meas T (pair 0)).sub (eval_meas T (pair (i+1))))
  · intro ω h
    rw [delta,evaluate h,evaluate h,Pi.sub_apply,shifted_pair]
    simp [eval,shift,left,sub_eq_add_neg]
  intro ω h
  rw [← pair_diff h,delta,evaluate h,evaluate h,Pi.sub_apply]

lemma phys_sq (P : Measure Ω) (N : Ω → Counts) (T : Time) (i : ℤ) :
    (∫ ω, (gap (N ω) T i / 2)^2 ∂P) = physical P N T i / 2 := by
  simp only [div_pow,integral_div,physical]
  ring

end Prices
open Prices MeasureTheory
universe u

theorem physicalFromPrice : PhysicalFromPrice.{u} := by
  intro hq Ω _ P _ N hN T _ hprices i hi
  have hp := hprices (pair 0) (pair i) (separated_pair hi)
  have he : ∀ᵐ ω ∂P, delta (N ω) T (pair 0) (pair i) = gap (N ω) T i / 2 :=
    (Cell.search_event hN).mono fun ω hn => pair_diff hn.1 T i
  have hl := shifted_gap hq hN T i
  refine ⟨he,hl,?_,?_⟩
  · apply (hp.1.const_mul (2:ℝ)).ae_eq
    filter_upwards [he] with ω h
    change 2 * delta (N ω) T (pair 0) (pair i) = _
    rw [h]
    ring
  have e₁ : (∫ ω, (delta (N ω) T (pair 0) (pair i))^2 ∂P) = physical P N T i / 2 := by
    refine Eq.trans (integral_congr_ae ?_) (phys_sq P N T i)
    exact he.mono fun _ h => congrArg (fun x : ℝ => x^2) h
  have e₂ : (∫ ω, (delta (N ω) T (left (pair 0)) (pair i))^2 ∂P) =
      physical P N T (i+1) / 2 :=
    (hl.pow (n := 2)).integral_eq.trans (phys_sq P N T (i+1))
  rw [hp.2.2.2.2,e₁,e₂]
  ring

end TetrominoDeposition.Sh.Vacancy
