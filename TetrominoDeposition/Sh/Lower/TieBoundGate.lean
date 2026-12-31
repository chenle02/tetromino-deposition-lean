/-
Le Chen. T:sh-order. Cost of one dyadic failure summed over the possible switch sites.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Cost
public import TetrominoDeposition.Sh.Contacts.BadGate
public import TetrominoDeposition.Sh.AnchorRedrawTarget
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical Contacts
open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed gate)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t s : Time} {n : ℕ} {a : ℤ} {om K c J D c' : ℝ}

lemma tie_separated (hn : 1 ≤ n) : Separated [(0,0)] [(n,0)] := by
  refine ⟨by simp,by simp,?_⟩
  intro x hx y hy
  rw [List.mem_singleton] at hx hy
  subst x
  subst y
  change (0:ℤ) < n
  exact_mod_cast (show 0 < n from hn)

/-- Only a measurable upper bound on E is needed. Use the actual
weight at order zero, read on good records. -/
lemma tie_gate (hc : Clocks P N) (hs : 0 < s) (hst : s ≤ t) (hn : 1 ≤ n)
    (m : ℕ) (F : ℤ → ℕ → Set ClockField)
    (hl : ∀ i, TestList P N (fun _ => full) s i om (1/8) K c (8*2^m)
      (fun e => e+m) (fun _ => 0) (fun _ => 0) (fun _ => univ) (F i))
    (hr : ∀ (i : ℤ) (U : Set ClockField), MeasurableSet U →
      let H := gate N (fun _ => full) s U
      let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}
      (∫⁻ p in H ∩ E, weight (N p) t [(0,0)] [(n,0)] a (8*2^m) 0 s ∂P) ≤
        ∑' j : ℕ, if 8*2^m ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p in H, weight (N p) t [(0,0)] [(n,0)] a (D * 2^j) 0 s ∂P) else 0)
    {E : Set Ω}
    (he : ∀ᵐ p ∂P, p ∈ E → Contact (N p) t s [(0,0)] [(n,0)] a (8*2^m) ∧
      ∃ i : ℤ, opposite (priced (N p) t s [(0,0)] [(n,0)] a i)
        (priced (N p) t s [(0,0)] [(n,0)] a (i+1)) ∧
        fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)) :
    P E ≤ failCost P N t s n a J D c' om m := by
  have hAB := tie_separated hn
  obtain ⟨U,mU,hU,hub⟩ := bad_gate_sum (J:=J) (D:=D) (c':=c') (om:=om) (K:=K)
    (c₀:=1/8) (c:=c) (h:=8*2^m) (lev:=fun _ e => e+m) (u:=fun _ _ => 0)
    (z:=fun _ _ => 0) (F:=F) pathMaxima hc hst hAB a 0 hl hr
  refine le_trans ?_ hub
  obtain ⟨f,mf,hf⟩ := weight_reader pathMaxima scoreMaxima t [(0,0)] [(n,0)] a (8*2^m) 0 s hs hst
  have hw : AEMeasurable (fun p => weight (N p) t [(0,0)] [(n,0)] a (8*2^m) 0 s) P := by
    refine (mf.comp hc.1).aemeasurable.congr ?_
    filter_upwards [(depth_and_good hc).2] with p hgood using hf _ hgood
  rw [← lintegral_indicator mU]
  have h := mul_meas_ge_le_lintegral₀ (hw.indicator mU) 1
  rw [one_mul] at h
  refine (measure_mono_ae ?_).trans h
  filter_upwards [(depth_and_good hc).2,he] with p hgood hp hE
  obtain ⟨hcon,hbad⟩ := hp hE
  have hu := (hU p hgood).mpr hbad
  change 1 ≤ U.indicator (fun q => weight (N q) t [(0,0)] [(n,0)] a (8*2^m) 0 s) p
  rw [indicator_of_mem hu]
  unfold Contacts.weight
  rw [indicator_of_mem (show s ∈ {v | Contact (N p) t v [(0,0)] [(n,0)] a (8*2^m)} from hcon),
    pow_zero]

end TetrominoDeposition.Sh.Lower
