/-
Le Chen. T:sh-order. Cost of a tie followed by a short wait. Book, Chapter 20,
E:sh-contacts-13. Compare Cell.PricesWaitCost. The extra unit is charged to the doubled
allowance, and the Q7 redraw is used at order zero.
-/
module

public import TetrominoDeposition.Sh.Lower.TieBoundLaunch
public import TetrominoDeposition.Sh.Lower.TieBoundGate
public import TetrominoDeposition.Sh.Lower.LocalTests
public import TetrominoDeposition.Sh.Contacts.Persistence
public import TetrominoDeposition.Cell.PricesWaitCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical Contacts
open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)
open Cell.Competition (launchAt dyadic_level)

universe u

lemma tie_bound (hL : AnchorSpatial.{u}) (hr : AnchorRedraw.{u}) (om : ℝ)
    (h0 : 0 < om) (h1 : om < 1) :
    ∃ J D c' : ℝ, 0 < J ∧ 1 ≤ D ∧ 0 < c' ∧ ∀ L : ℕ, ∃ Δ : Time, 0 < Δ ∧ Δ ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t s : Time, 0 < s → s ≤ t →
        ∀ n : ℕ, 1 ≤ n → ∀ a : ℤ, P {ω | lineTie (N ω) t s n a Δ} ≤
          failCost P N t s n a J D c' om L +
            ∑' e : ℕ, failCost P N t s n a J D c' om (L+e) := by
  obtain ⟨K,c,hK,hc,H⟩ := local_tests hL om h0 h1
  obtain ⟨J,D,c',hJ,hD,_,hc',red⟩ := hr om h0 h1 (1/8) K c (by norm_num) (by linarith) hc
  refine ⟨J,D,c',zero_lt_one.trans_le hJ,hD,hc',fun L => ?_⟩
  obtain ⟨Δ,hΔ,hΔ1,hp⟩ := short_length om c L
  refine ⟨Δ,hΔ,hΔ1,?_⟩
  intro Ω _ P _ N hN t s hs hst n hn a
  have hr' := red Ω P N hN t s hs hst _ _ (tie_separated hn) a
  let d := fun (ω : Ω) (i : ℤ) => |continuation (N ω) s (i+1) - continuation (N ω) s i|
  let pair := fun (ω : Ω) (i : ℤ) =>
    opposite (priced (N ω) t s [(0,0)] [(n,0)] a i) (priced (N ω) t s [(0,0)] [(n,0)] a (i+1))
  let touch := fun (ω : Ω) (i : ℤ) =>
    Contact (N ω) t s [(0,0)] [(n,0)] a (1 + d ω i)
  have key : ∀ (m : ℕ) (E : Set Ω) (F : ℤ → ℕ → Set ClockField),
      (∀ i, TestList P N (fun _ => full) s i om (1/8) K c (8*2^m)
        (fun e => e+m) (fun _ => 0) (fun _ => 0) (fun _ => univ) (F i)) →
      (∀ᵐ ω ∂P, ω ∈ E → ∃ i, pair ω i ∧ touch ω i ∧ d ω i ≤ 4*2^m ∧
        fieldOf (N ω) full ∈ failed s (fun _ => univ) (F i)) →
      P E ≤ failCost P N t s n a J D c' om m := by
    intro m E F hl he
    have hm := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)
    refine tie_gate (J:=J) (D:=D) (c':=c') (om:=om) (K:=K) (c:=c)
      (a:=a) hN hs hst hn m F hl (fun i => hr' i 0 (8*2^m) (by linarith) (fun e => e+m) (fun _ => 0) (fun _ => 0) (F i) (hl i)) ?_
    filter_upwards [he] with ω hw he'
    obtain ⟨i,hi,ht,hd,hf⟩ := hw he'
    exact ⟨Contact.mono ht (by linarith), i, hi, hf⟩
  let small := {ω | ∃ i, pair ω i ∧ touch ω i ∧ d ω i ≤ 4*2^L ∧
    fieldOf (N ω) full ∈ launchAt s Δ i}
  let large := fun m : ℕ => {ω | ∃ i, pair ω i ∧ touch ω i ∧ d ω i ≤ 4*2^m ∧
    2*2^m < d ω i}
  have sub : {ω | lineTie (N ω) t s n a Δ} ⊆ small ∪ ⋃ e, large (L+e) := by
    rintro ω ⟨i,hi,hf,ht⟩
    rcases le_or_gt (d ω i) (4*2^L) with hd|hd
    · exact Or.inl ⟨i,hi,ht,hd,hf⟩
    obtain ⟨e,hlo,hhi⟩ := dyadic_level hd
    exact Or.inr (mem_iUnion.2 ⟨e,i,hi,ht,hhi,hlo⟩)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_
    ((measure_iUnion_le _).trans (tsum_le_tsum fun e => ?_))))
  · refine key L small (shortTests s Δ) (short_list (om:=om) (c:=c) hN hK L hΔ1 hp s)
      (ae_of_all _ ?_)
    rintro ω ⟨i,hi,ht,hd,hf⟩
    exact ⟨i,hi,ht,hd,0,mem_univ _,hf⟩
  · choose F hl hae using fun i : ℤ => H Ω P N hN s i (L+e)
    refine key (L+e) _ F hl ?_
    filter_upwards [ae_all_iff.2 hae] with ω hw he
    obtain ⟨i,hi,ht,hhi,hlo⟩ := he
    exact ⟨i,hi,ht,hhi,hw i hlo⟩

end TetrominoDeposition.Sh.Lower
