/- Le Chen. V.4. Compare every priced list in the band to a
single deterministic list carrying zero offers. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.End
public import TetrominoDeposition.Sh.VacancyTarget
public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

open Shells.Diameter (grid grid_mem)

variable {n : Counts} {T : Time} {W d h H : ℝ} {A B : Sources} {p : History}

def Band (W : ℝ) (B : Sources) : Prop :=
  (∀ i, |(B.site i : ℝ)| ≤ W) ∧ (∀ i, B.offer i = 0) ∧
    ∀ x : ℤ, |(x : ℝ)| ≤ W → ∃ i, B.site i = x

lemma band_exists (hW : 0 ≤ W) : ∃ B, Band W B := by
  have hz : (0:ℤ) ∈ grid W := grid_mem.mpr (by simpa using hW)
  let e := (grid W).equivFin
  refine ⟨⟨_,Finset.card_pos.mpr ⟨_,hz⟩,fun i => (e.symm i).val,fun _ => 0⟩,
    fun i => grid_mem.mp (e.symm i).property,fun _ => rfl,?_⟩
  intro x hx
  let i : ↥(grid W) := ⟨x,grid_mem.mpr hx⟩
  exact ⟨e i,congrArg Subtype.val (e.symm_apply_apply i)⟩

lemma maximum_eq (hn : good n) (A : Sources) (T : Time) :
    IsGreatest (totals n A (pre T) (post 0)) (Vacancy.maximum n T A) := by
  obtain ⟨v,hv⟩ := totals_max hn A (full_span T)
  rwa [Vacancy.maximum,hv.csSup_eq]

lemma close_band (hn : good n) (hB : Band W B)
    (ho : ∀ i : ℤ, |(i : ℝ)| ≤ W → |flatPay n T i - flatPay n T 0| ≤ d)
    (hH : h + 2*d ≤ H)
    (hA : ∀ i, |(A.site i : ℝ)| ≤ W) (hp : path n (pre T) (post 0) p)
    (hv : ∃ v, fromList A p v ∧ Vacancy.maximum n T A - v ∈ Icc 0 h) :
    ∃ v, fromList B p v ∧ Vacancy.maximum n T B - v ∈ Icc 0 H := by
  obtain ⟨v,⟨i,hi,rfl⟩,_,hv⟩ := hv
  obtain ⟨j,hj⟩ := hB.2.2 _ (hA i)
  have hb : fromList B p (pay p) := ⟨j,hi.trans hj.symm,by rw [hB.2.1,zero_add]⟩
  have hm := maximum_eq hn B T
  refine ⟨pay p,hb,sub_nonneg.mpr (hm.2 ⟨p,hp,hb⟩),?_⟩
  obtain ⟨q,hq,k,hk,he⟩ := hm.1
  rw [hB.2.1,zero_add] at he
  have hq' : pay q ≤ flatPay n T (B.site k) := (flat_max hn T (B.site k)).2 ⟨q,hq,hk,rfl⟩
  obtain ⟨w,hw,hw',he'⟩ := (flat_max hn T (A.site i)).1
  have hh : A.offer i + pay w ≤ Vacancy.maximum n T A :=
    (maximum_eq hn A T).2 ⟨w,hw,i,hw',rfl⟩
  have h₁ := (abs_le.mp (ho _ (hA i))).1
  have h₂ := (abs_le.mp (ho _ (hB.1 k))).2
  linarith only [h₁,h₂,hH,hq',hh,hv,he,he']

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
