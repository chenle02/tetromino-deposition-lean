/-
Le Chen. A path outside the occupied trace still passes in the exchanged record. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.FreshUnion
public import TetrominoDeposition.Shells.Selected.TraceFine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

open scoped ENNReal
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v : ℝ} {A F : Set AxisZ} {J : Test}

lemma fresh_retain (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (hL : 0 ≤ L) {p : History} (hp : J.passes v a t (x,f) p)
    (ho : ∀ u ∈ Ioc a (a+t), OffTrace a L D u (p.site (before u)))
    (hE : Reads (fun X => ∃ p, J.passes v a t X p) E) :
    ((swapBand a L D (x,y)).2,f) ∈ E := by
  classical
  obtain ⟨h,_,hk⟩ := safe_swapBand hs ha hL D
  refine (hE.2 _ (h.2.1.axis hf)).mpr ⟨p,Diameter.splice_persist hp.1 ?_,hp.2⟩
  intro u hu hv e
  have hl : a ≤ u := Prod.Lex.monotone_fst _ _ hu
  have hr : u ≤ a+t := Prod.Lex.monotone_fst _ _ hv
  rcases (ha.trans hl).eq_or_lt with he | hpos
  · rw [← he]
    exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
  rw [half_launch hpos,half_launch hpos,hk,Real.coe_toNNReal _ hpos.le]
  rcases hl.eq_or_lt with he | hh
  · subst u
    split
    · rfl
    · exact iff_of_false (hx _) (hy _)
  · rw [ite_eq_left (ho u ⟨hh,hr⟩)]

lemma alternate_eventually (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (ht : 0 ≤ t) (hT : a+t ≤ T)
    (hE : Reads (fun X => ∃ p, J.passes v a t X p) E)
    (hF : Reads (Avoiding v T a t site r right J) F)
    {C : ∀ n : ℕ, (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ (n : ℕ) i, Reads (Draw T a (t/n) site r right i) (C n i)) (hw : (x,f) ∈ A ∩ F) :
    ∀ᶠ n : ℕ in atTop, ((x,f),y) ∈ Alternate a (t/n) A E (C n) := by
  have hreg := hs.1.axis hf
  obtain ⟨q,p,hq,hp,h⟩ := (hF.2 _ hreg).mp hw.2
  have hq' := chosen_slab hq
  filter_upwards [fine_actions hreg hp.1.1 hq'.1 h t,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨D,hD⟩ := trace_exists q a (t/n) n
  have h₀ := div_nonneg ht (Nat.cast_nonneg n)
  have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn'.ne')
  refine mem_iUnion.mpr ⟨D,⟨hw.1,((hc n D).2 _ hreg).mpr ⟨q,hq,hD⟩⟩,?_⟩
  exact fresh_retain hs hf ha hx hy h₀ hp (trace_separated hp.1 hq' h ha hT h₀ he hn hD) hE

end TetrominoDeposition.Shells.Selected
