/-
Le Chen. Weighted cost of a successful change at one cut and price. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.DrawMenuCount
public import TetrominoDeposition.Sh.Contacts.Order
public import TetrominoDeposition.Sh.Contacts.ReaderPrefix
public import TetrominoDeposition.Sh.Contacts.ReaderMark
public import TetrominoDeposition.Sh.Contacts.Charge
public import TetrominoDeposition.Sh.Contacts.WeightedPrefix

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField fieldOf clocksOf restart_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (prefixAt)

/-- No measurable choice of redraw level or centre is needed. The switch
in the old record is readable from the unchanged prefix of the new one. -/
lemma draw_menu {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} (hc : MarkedClocks 1 μ N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {s t : Time} (hst : s ≤ t)
    {A B : Sources} (hAB : Separated A B) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    {K D : ℕ} (S : ℤ → Set ℤ) (u v : Fin K → Time)
    (huv : ∀ j, u j ≤ v j) (hvs : ∀ j, v j ≤ s)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) (W : Ω → ℝ≥0∞)
    (win : ∀ᵐ x ∂μ, W x ≠ 0 → ∃ (j : Fin K) (z i : ℤ), |z-i| ≤ (D : ℤ) ∧
      opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)) ∧
      ε ≤ μ {y | W x ≤ charge (countsOf (redraw (S z) (u j) (v j)
        (fieldOf (N x) full) (fieldOf (N y) full))) t A B a L R k X (s : ℝ)}) :
    ε * (∫⁻ x, W x ∂μ) ≤ ((K : ℝ≥0∞) * ((2*D+1 : ℕ) : ℝ≥0∞)) *
      ∫⁻ x, charge (N x) t A B a L R k X (s : ℝ) ∂μ := by
  obtain ⟨f,mf,hf⟩ := charge_reader hp hs t A B a L R k X
    (fun i => markedCuts_reader hp hs t A B a i R)
  choose G mG hG using opposite_reader hp hst A B a
  let T := fun i => prefixAt s ⁻¹' G i
  let g := fun x : ClockField => f (countsOf x, (s : ℝ))
  let O := clocksOf N (fun _ => full)
  have mg : Measurable g := mf.comp (countsOf_meas.prodMk measurable_const)
  have mT : ∀ i, MeasurableSet (T i) := fun i => restart_meas (fun _ => s) (mG i)
  let Q := ℤ × Fin K × Fin (2*D+1)
  let box := fun q : Q => S (q.1 + q.2.2.val - (D : ℤ))
  let H := fun q : Q => (T q.1).indicator g
  have mH : ∀ q, Measurable (H q) := fun q => mg.indicator (mT q.1)
  have fresh := ae_all_iff.mpr fun j : Fin K => ae_all_iff.mpr fun z : ℤ =>
    Measure.ae_ae_of_ae_prod (redraw_good_prefix hc (S z) (huv j) (hvs j) t)
  refine (weighted_draw hc box (fun q => u q.2.1) (fun q => v q.2.1)
    (fun q => huv q.2.1) hε W H mH ?_).trans ?_
  · filter_upwards [win, fresh, (depth_and_good hc.1).2] with x hx herr hn hW
    obtain ⟨j,z,i,hzi,hi,hw⟩ := hx hW
    obtain ⟨d,hd⟩ := DrawMenu.offset hzi
    refine ⟨(i,j,d), hw.trans (measure_mono_ae ?_)⟩
    filter_upwards [herr j z] with y hy hyW
    let Z := redraw (S z) (u j) (v j) (O x) (O y)
    have hZ : good (countsOf Z) := hy.2.1
    have eZ : prefixAt s (O x) = prefixAt s Z := hy.2.2.1
    have hz : Z ∈ T i := by
      change prefixAt s Z ∈ G i
      rw [← eZ]
      exact (hG i _ hn).mpr hi
    change W x ≤ (T i).indicator g
      (redraw (S (i + d.val - (D : ℤ))) (u j) (v j) (O x) (O y))
    rw [hd]
    change W x ≤ (T i).indicator g Z
    rw [indicator_of_mem hz]
    exact le_trans hyW (hf _ hZ (s : ℝ)).symm.le
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [(depth_and_good hc.1).2] with x hn
    have e : g (O x) = charge (N x) t A B a L R k X (s : ℝ) := by
      have h : countsOf (O x) = N x := countsOf_field hn.1 full
      unfold g
      rw [h, hf _ hn]
    rw [← e]
    refine DrawMenu.count K D T g (O x) ?_
    intro i j hi hj
    exact (arrivalMonge hp hn hst hAB).opposite_unique ((hG i _ hn).mp hi) ((hG j _ hn).mp hj)

end TetrominoDeposition.Sh.Contacts
