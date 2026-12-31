/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Use the moved half of the original
clock record as the first slab sample. The new origin is quiet almost surely. No measurability
of Together is assumed. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSlab
public import TetrominoDeposition.Shells.HistoryJoin.Clocks
public import TetrominoDeposition.Mix.ZeroTails.Box

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

lemma full_ae {B : Ω → Cell.Bits} (hc : MarkedClocks 1 P N B) :
    ∀ᵐ w ∂P, B w = full := by
  have h : ∀ᵐ w ∂P, ∀ i, B w i = true := ae_all_iff.mpr fun i => by
    have hi := hc.2.2.2.2 i
    rw [bernoulliMeasure_one] at hi
    exact hasLaw_dirac_iff.mp hi
  exact h.mono fun _ hw => funext hw

lemma swap_regular {X : Cell.AxisZ} (hx : RegularAxis X) : RegularAxis X.swap := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hx
  exact ⟨m,n,c,b,hm,hn,rfl⟩

lemma shift (hN : Clocks P N) (H : Time) :
    ∃ R : Ω × Ω → Counts, Clocks (P.prod P) R ∧
    ∀ᵐ w ∂P.prod P, ∀ Z : Cell.RecordZ,
      Moves (N w.2) H (Cell.stored R (fun _ => full) w, Z) := by
  have hc : MarkedClocks 1 P N (fun _ => full) := Mix.ZeroTails.all_sticky hN
  let f := Cell.stored N (fun _ => full)
  let F := Prod.map f f
  obtain ⟨C,-,hC,hP⟩ := axisShift.{u}
  let T := C (-(H:ℝ)) 0
  have hT : MeasurePreserving (Prod.swap ∘ T)
      ((P.map f).prod (P.map f)) ((P.map f).prod (P.map f)) :=
    Measure.measurePreserving_swap.comp (hP 1 Ω P N _ hc (-(H:ℝ)) 0).1
  obtain ⟨hR,he⟩ := HistoryJoin.moved_clocks hc hT
    (fun X hx => swap_regular (hC _ _ X hx).1)
  refine ⟨_,hR.1,?_⟩
  filter_upwards [he,full_ae hR,AxisShift.quiet_pair hc (-(H:ℝ))] with w hw hb hq
  have hy := congrArg Prod.snd hw.2
  rw [comp_apply] at hb
  rw [hb] at hy
  intro Z t i e ht ht'
  have lo : -(H:ℝ) ≤ t := Gradient.time_mono ht
  have hi : t ≤ 0 := Gradient.time_mono ht'
  have hp : Launch (Exchange.pastAxis (N w.2) full) t (i,e) ↔ Launch (F w) t (i,e) := by
    simp only [Launch, ite_eq_right hi.not_gt]
    rfl
  rw [hp]
  rcases (neg_le_iff_add_nonneg'.mp lo).eq_or_lt with hz|hz
  · have ht0 : t = -(H:ℝ) := by linarith
    rw [ht0,neg_add_cancel]
    exact iff_of_false (AxisShift.no_zero _ _) (hq.2 _)
  have hm := (hC (-(H:ℝ)) 0 (F w) hq.1).2 (t+H) i e
  rw [add_zero,add_neg_cancel_right,and_iff_right (by linarith)] at hm
  refine Iff.trans ?_ hm
  simp only [Launch, ite_eq_left (show 0 < t+(H:ℝ) by linarith)]
  change _ ↔ Graphical.ring (fun j u => ((T (F w)).1 (j,e) u).toNat) _ _
  change (T (F w)).1 = _ at hy
  rw [hy]
  rfl

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
