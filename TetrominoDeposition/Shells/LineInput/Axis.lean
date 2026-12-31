/-
Le Chen. Local finiteness at one site across both halves. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
public import TetrominoDeposition.Cell.DepthClosure

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

open CuttingPlanarity

abbrev pair (n m : Counts) (k l : Cell.Bits) : Cell.AxisZ :=
  (Cell.storeField (Cell.fieldOf n k),Cell.storeField (Cell.fieldOf m l))

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

lemma regular_pair (hn : regular n) (hm : regular m) : RegularAxis (pair n m k l) :=
  ⟨n,m,k,l,hn,hm,rfl⟩

lemma positive {t : ℝ} {e : Bool} (hn : regular n) (ht : 0 < t)
    (h : Launch (pair n m k l) t (i,e)) : ring n i t.toNNReal := by
  simp only [Launch,ite_eq_left ht,abs_of_pos ht,Cell.storeField,Cell.fieldOf,
    Int.toNat_natCast] at h
  exact ((Cell.stream_ring hn k e).mp h).1

lemma negative {t : ℝ} {e : Bool} (hm : regular m) (ht : t < 0)
    (h : Launch (pair n m k l) t (i,e)) : ring m i (-t).toNNReal := by
  simp only [Launch,ite_eq_right ht.not_gt,abs_of_neg ht,Cell.storeField,Cell.fieldOf,
    Int.toNat_natCast] at h
  exact ((Cell.stream_ring hm l e).mp h).1

lemma finite_times (hX : RegularAxis X) (a b : Layer) (i : ℤ) :
    {t | a ≤ before t ∧ after t ≤ b ∧ ∃ e, Launch X t (i,e)}.Finite := by
  obtain ⟨n,m,k,l,hn,hm,rfl⟩ := hX
  have hp := (hn i).2.2.2.1 (time b).toNNReal
  have hq := (hm i).2.2.2.1 (-time a).toNNReal
  refine ((hp.image (fun r : Time => (r : ℝ))).union
    (hq.image (fun r : Time => -(r : ℝ)))).subset ?_
  rintro t ⟨ha,hb,e,ht⟩
  rcases (launch_ne_zero ht).lt_or_gt with h | h
  · have hx : time a ≤ t := Prod.Lex.monotone_fst _ _ ha
    exact .inr ⟨(-t).toNNReal,⟨Real.toNNReal_mono (neg_le_neg hx),
      negative hm h ht⟩,by simp [neg_nonneg.mpr h.le]⟩
  · have hx : t ≤ time b := Prod.Lex.monotone_fst _ _ hb
    exact .inl ⟨t.toNNReal,⟨Real.toNNReal_mono hx,positive hn h ht⟩,Real.coe_toNNReal _ h.le⟩

end TetrominoDeposition.Shells.LineInput
