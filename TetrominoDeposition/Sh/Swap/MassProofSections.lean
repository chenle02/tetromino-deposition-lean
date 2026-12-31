/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofReader

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Cuts.Data} {L : ℝ}

open Vacancy (X)

def entry (P : Measure Ω) (N : Ω → Counts) (d : Cuts.Data) (L : ℝ) (U : Set Cut) :
    Ordered.Totals :=
  ⟨Cuts.x P N d.T d.A d.j d.r, Cuts.y P N d.T d.A d.j d.r,
    ∫ o in U, ∫ ω, clip d L (N ω) o ∂P ∂cuts 1 d.T,
    ∫ o in U, ∫ ω, meet d (N ω) o ∂P ∂cuts 1 d.T⟩

lemma entry_table {n : ℕ} {ζ : ℝ} (hn : 1 ≤ (n:ℝ)) (hz : 0 < ζ)
    (P : Measure Ω) (N : Ω → Counts) (b ρ a : ℝ) (l : Ordered.Offers) :
    entry P N (data n ζ a l) (cap b n) (bulk n (data n ζ a l).T ρ) =
      table P N b n (horizon ζ n) ρ l := by
  unfold entry data table
  dsimp only
  rw [hor_time hn hz]
  rfl

lemma full {f : Counts → Cut → ℝ}
    (h : Integrable (fun x : Cut × Ω => f (N x.2) x.1) ((cuts 1 d.T).prod P)) :
    (∫ o, ∫ ω, f (N ω) o ∂P ∂cuts 1 d.T) =
      ∫ ω, (∫ o, f (N ω) o ∂cuts 1 d.T) ∂P :=
  (integral_prod _ h).symm.trans (integral_prod_symm _ h)

lemma part {f : Counts → Cut → ℝ} (U : Set Cut)
    (h : Integrable (fun x : Cut × Ω => f (N x.2) x.1) ((cuts 1 d.T).prod P)) :
    Integrable (fun ω => ∫ o in U, f (N ω) o ∂cuts 1 d.T) P ∧
    (∫ o in U, ∫ ω, f (N ω) o ∂P ∂cuts 1 d.T) =
      ∫ ω, (∫ o in U, f (N ω) o ∂cuts 1 d.T) ∂P := by
  have hi := h.mono_measure (Measure.prod_mono
    (Measure.restrict_le_self (s := U)) le_rfl)
  exact ⟨hi.integral_prod_right,(integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

def kept (d : Cuts.Data) (L : ℝ) (U : Set Cut) (m : Counts) :=
  (∫ o in U, clip d L m o ∂cuts 1 d.T) + ∫ o in U, meet d m o ∂cuts 1 d.T

lemma entries (hv : AnchorVacancyLaws.{u}) (hn : Clocks P N)
    (ht : 0 < d.T) (hs : Separated d.A d.right) (hl : 0 < L) (U : Set Cut) :
    let z := entry P N d L U
    0 ≤ z.bulkX ∧ 0 ≤ z.bulkY ∧ z.bulkX ≤ z.x ∧ z.bulkY ≤ z.y ∧
    z.x + z.y = (∫ ω, d.mass (N ω) univ ∂P) ∧
    z.bulkX + z.bulkY = (∫ ω, kept d L U (N ω) ∂P) ∧
    Integrable (fun ω => kept d L U (N ω)) P := by
  obtain ⟨hx,hy,hc⟩ := integrals hv hn ht hs hl
  have px := part (d := d) (f := clip d L) U hc
  have py := part (d := d) (f := meet d) U hy
  have hw : ∀ᵐ ω ∂P, ∀ᵐ o ∂cuts 1 d.T,
      clip d L (N ω) o ∈ Icc 0 (X (N ω) d.T d.A d.right o) ∧ 0 ≤ meet d (N ω) o := by
    filter_upwards [(depth_and_good hn).2] with ω hm
    filter_upwards [inside_age d] with o ho
    exact ⟨clip_bounds ht hs hl hm ho, ((hv.2.1 _ ht _ _ hs).2 _ hm o ho).2.1⟩
  let f := fun m => X m d.T d.A d.right
  dsimp only [entry,Cuts.x,Cuts.y,Vacancy.mass]
  erw [px.2,py.2,full (d := d) (f := f) hx,full (d := d) (f := meet d) hy]
  refine ⟨integral_nonneg_of_ae ?_,integral_nonneg_of_ae ?_,
    integral_mono_ae px.1 hx.integral_prod_right ?_,
    integral_mono_ae py.1 hy.integral_prod_right ?_,?_,?_,px.1.add py.1⟩
  · filter_upwards [hw] with ω h
    exact integral_nonneg_of_ae (ae_restrict_of_ae (h.mono fun _ ho => ho.1.1))
  · filter_upwards [hw] with ω h
    exact integral_nonneg_of_ae (ae_restrict_of_ae (h.mono fun _ ho => ho.2))
  · filter_upwards [hw,hc.prod_left_ae,hx.prod_left_ae] with ω h ic ix
    exact (setIntegral_le_integral ic (h.mono fun _ ho => ho.1.1)).trans
      (integral_mono_ae ic ix (h.mono fun _ ho => ho.1.2))
  · filter_upwards [hw,hy.prod_left_ae] with ω h iy
    exact setIntegral_le_integral iy (h.mono fun _ ho => ho.2)
  · rw [← integral_add hx.integral_prod_right hy.integral_prod_right]
    apply integral_congr_ae
    filter_upwards [hx.prod_left_ae,hy.prod_left_ae] with ω ix iy
    unfold Cuts.Data.mass
    rw [Measure.restrict_univ]
    exact (integral_add ix iy).symm
  · exact (integral_add px.1 py.1).symm

end Restore

end TetrominoDeposition.Sh.Swap
