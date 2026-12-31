/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Pay the best arrival and the best continuation on
the two exterior faces. Adapted from Exchange.OptionsPrices. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofPriceRead

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.PriceRead (only only_iff only_finite arrive_finite finite sum_meas)
open Shells.Count (Rewards whole)
variable {N a t y V w b : ℝ} {Y : AxisZ} {f : Rewards} {j : Bool} {g : ℤ → ℤ → WithBot ℝ}
  {q : History}

def Runs (P : History → Prop) (f : Price) (p : History) (s : ℝ) := P p ∧ scored f p s

def Opt (P : History → Prop) (f : Price) (M : WithBot ℝ) : Prop :=
  Shells.Best {s | ∃ p, Runs P f p s} M

lemma opt_iff {P : History → Prop} {f : Price} {M : ℝ} :
    Opt P f ↑M ↔ (∃ p, Runs P f p M) ∧ ∀ q u, Runs P f q u → u ≤ M := by
  constructor
  · rintro (⟨_,h⟩|⟨m,hm,he⟩)
    · exact (WithBot.coe_ne_bot h).elim
    obtain rfl := WithBot.coe_injective he
    exact ⟨hm.1,fun q _ hq => hm.2 ⟨q,hq⟩⟩
  · rintro ⟨h,h'⟩
    exact .inr ⟨M,⟨h,fun _ ⟨q,hq⟩ => h' q _ hq⟩,rfl⟩

def AtFaces (N a t : ℝ) (Y : AxisZ) (f : Rewards) (j : Bool)
    (g : ℤ → ℤ → WithBot ℝ) : Prop :=
  ∀ i k, ∃ A Z : WithBot ℝ, Opt (Into Y a i) (Faces (f j).1 free) A ∧
    Opt (OutOf Y N (a+t) k) (Faces free (f j).2) Z ∧ g i k = A + Z

lemma into_scores (l : Ordered.Offers) (X : AxisZ) (lo : ℝ) (i : ℤ) :
    Runs (fun p => p.Across X none (before 0) (before lo)) (Faces (arrive l) (only i)) =
      Runs (Into X lo i) (Faces (arrive l) free) := by
  funext p s
  refine propext ⟨?_,?_⟩
  · rintro ⟨hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    obtain ⟨h1,h2⟩ := only_iff.mp hw
    exact ⟨⟨hp,h1⟩,_,⟨u,w,hu,h2,rfl⟩,rfl⟩
  · rintro ⟨⟨hp,h1⟩,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    exact ⟨hp,_,⟨u,w,hu,only_iff.mpr ⟨h1,hw⟩,rfl⟩,rfl⟩

lemma out_scores (X : AxisZ) (N hi : ℝ) (k : ℤ) :
    Runs (fun p => p.Across X none (after hi) (after N)) (Faces (only k) free) =
      Runs (OutOf X N hi k) (Faces free free) := by
  funext p s
  refine propext ⟨?_,?_⟩
  · rintro ⟨hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    obtain ⟨h1,h2⟩ := only_iff.mp hu
    exact ⟨⟨hp,h1⟩,_,⟨u,w,h2,hw,rfl⟩,rfl⟩
  · rintro ⟨⟨hp,h1⟩,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    exact ⟨hp,_,⟨u,w,only_iff.mpr ⟨h1,hu⟩,hw,rfl⟩,rfl⟩

theorem priceSupply (l : Ordered.Offers) (N lo hi : ℝ) :
    ∃ f : AxisZ → ℤ → ℤ → WithBot ℝ,
      (∀ r : ℝ, ∀ i k, MeasurableSet {X | (r:WithBot ℝ) ≤ f X i k}) ∧
      OffBox lo hi univ f ∧
      ∀ X, RegularAxis X → FiniteSearch X → ∀ i k, ∃ A Z : WithBot ℝ,
        Opt (Into X lo i) (Faces (arrive l) free) A ∧
        Opt (OutOf X N hi k) (Faces free free) Z ∧ f X i k = A + Z := by
  refine ⟨fun X i k => finite (top (before 0) (before lo) (arrive l) (only i) X) +
    finite (top (after hi) (after N) (only k) free X),
    fun r i k => sum_meas top_meas top_meas r,fun X Y hX hY he => ?_,fun X hX hf i k => ?_⟩
  · funext i k
    have e1 : scores (before 0) (before lo) (arrive l) (only i) X =
        scores (before 0) (before lo) (arrive l) (only i) Y := scores_congr fun t _ h z =>
      he t z fun hk => absurd ((Diameter.splice_before_lt_after t).trans_le h)
        (not_lt.mpr (Count.window_start hk.1.1))
    have e2 : scores (after hi) (after N) (only k) free X =
        scores (after hi) (after N) (only k) free Y := scores_congr fun t h _ z =>
      he t z fun hk => absurd (h.trans_lt (Diameter.splice_before_lt_after t))
        (not_lt.mpr (Count.window_stop hk.1.2))
    simp only [top_eq hX,top_eq hY,e1,e2]
  · refine ⟨_,_,?_,?_,rfl⟩
    · have h := top_maximum (T := only i) (a := before 0) (c := before lo) hX hf (arrive_finite l)
      change Opt _ _ _ at h
      unfold Opt at h ⊢
      rwa [into_scores] at h
    · have h := top_maximum (T := free) (a := after hi) (c := after N) hX hf (only_finite k)
      change Opt _ _ _ at h
      unfold Opt at h ⊢
      rwa [out_scores] at h

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
