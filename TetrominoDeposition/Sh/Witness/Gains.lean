/-
Le Chen. T:sh-order, I12c. Both missing-site gains have short support. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Labels
public import TetrominoDeposition.Sh.Witness.Survival
public import TetrominoDeposition.Bar.PriceIntProofTable

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma measurable_prices (P : PriceUnits) (hq : d.Quiet) :
    MeasurableSet (d.data.prices d.o.2) := by
  have he : d.data.prices d.o.2 = (fun b : ℝ => 4*b) ⁻¹'
      Bar.priceSet Bar.move d.m edgeMarks d.r d.H (uprightOffers d.list) d.o :=
    Set.ext fun b => ((P d.m hq.1 _ _ (cut_range hq).2.le d.list d.o).2.1 b).1.symm
  rw [he]
  exact (Bar.priceSection d.m hq.1 _ _ _ _).1.preimage (measurable_const.mul measurable_id)

namespace Datum

variable (d : Datum) (b : ℝ) (c : Bool)

def vac := d.data.vacancy d.o.2 b c
def V := (d.vac b c).2 + cont d.m d.r (d.vac b c).1
def G := d.data.updated (if c then d.o.2+1 else d.o.2) b
def total := max d.data.M (d.data.J+b)
def diff := d.V b c - d.G b c

end Datum

lemma gain_eq (d : Datum) (b : ℝ) (c : Bool) :
    d.data.gain d.o.2 b c none = max (d.diff b c) 0 := rfl

lemma gains (d : Datum) (b : ℝ) :
    d.data.density d.o.2 b = max (d.diff b false) 0 + max (d.diff b true) 0 := rfl

lemma vac_bounds (hp : b ∈ d.data.prices d.o.2) (c : Bool) :
    |(d.vac b c).1 - d.o.2| ≤ 1 ∧
    (d.vac b c).2 ≤ d.A + 1 ∧ (d.vac b c).2 ≤ d.B + b + 1 := by
  obtain ⟨_,_,hu,hw⟩ := reads hp
  simp only [Datum.vac,CutData.vacancy,hu,hw]
  split_ifs <;> simp only [abs_le] <;>
    exact ⟨by omega,(min_le_left _ _).trans (by linarith),
      (min_le_right _ _).trans (by linarith)⟩

lemma diff_bounds (hq : d.Quiet) (hn : Near d R)
    (hp : b ∈ d.data.prices d.o.2) (c : Bool) :
    d.diff b c ≤ R + 1 ∧ d.diff b c + |d.A - (d.B+b)| ≤ R + 1 := by
  obtain ⟨ha,hb,_,_⟩ := reads hp
  obtain ⟨hx,hy,hz⟩ := vac_bounds hp c
  let x := (d.vac b c).1
  have h₁ : d.A + cont d.m d.r x - R ≤ d.G b c :=
    lower hq hn _ (by simp : |d.o.2-d.o.2| ≤ 1) hx ha.ge
  have h₂ : d.B + b + cont d.m d.r x - R ≤ d.G b c :=
    lower hq hn _ (by simp : |d.o.2+1-d.o.2| ≤ 1) hx hb.ge
  change (d.vac b c).2 + cont d.m d.r x - d.G b c ≤ _ ∧
    (d.vac b c).2 + cont d.m d.r x - d.G b c + _ ≤ _
  refine ⟨by linarith only [hy,h₁],?_⟩
  rw [abs_eq_max_neg,add_max]
  apply max_le <;> linarith only [hy,hz,h₁,h₂]

lemma some_gain (h : 0 < d.data.density d.o.2 b) : ∃ c, 0 < d.diff b c := by
  rw [gains] at h
  by_contra! hh
  rw [max_eq_right (hh false),max_eq_right (hh true)] at h
  linarith

lemma positive_price (P : PriceUnits) (hq : d.Quiet) (h : 0 < d.data.X d.o.2) :
    ∃ b ∈ d.data.prices d.o.2, ∃ c, 0 < d.diff b c := by
  by_contra! hh
  have he : (∫ b in d.data.prices d.o.2, d.data.density d.o.2 b) =
      ∫ _ in d.data.prices d.o.2, (0:ℝ) := by
    refine setIntegral_congr_fun (measurable_prices P hq) ?_
    intro b hb
    rw [gains,max_eq_right (hh b hb false),max_eq_right (hh b hb true),add_zero]
  unfold CutData.X at h
  rw [he,integral_zero] at h
  exact lt_irrefl _ h

end TetrominoDeposition.Sh.Upright.Witness
