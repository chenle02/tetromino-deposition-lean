/-
Le Chen. P:sh-chord A4a. Pairing for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/SlideMean, ChildSlidePair, AverageDifference, ChildModels, TranslatedFamilies.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.ClipChange

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (freshEnergy slideRecord average_two across averageSlide clippedChild pairing
  shifts pairing_sub_left shifts_pos clip_uniform slide_bound translation_price sub_times)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : Inputs μ ρ frames labels)

section SlideMean

omit [IsProbabilityMeasure P] in
include hc in
lemma RecordModel.average_two (hp : RecordModel P ρ J D Φ X) (t l : Time) (W L : ℕ) :
    MemLp (averageSlide Φ t l W L ∘ D) 2 P := by
  have hi := memLp_finsetSum (shifts L) (fun a _ => (hp.shifted hc t l (-(a*(W:ℤ)))).mem)
  simpa only [averageSlide,Function.comp_def,div_eq_mul_inv] using
    hi.mul_const (((shifts L).card:ℝ)⁻¹)

omit [IsProbabilityMeasure P] in
include hc in
lemma RecordModel.average_pair (hp : RecordModel P ρ J D Φ X)
    {Ψ : Catalogue → ℝ} {Y : FilmL ρ} (hq : RecordModel P ρ J D Ψ Y)
    (t l : Time) (W L : ℕ) :
    pairing P (Φ ∘ D) (averageSlide Ψ t l W L ∘ D) =
      (∑ a ∈ shifts L, pairing P (Φ ∘ D) (Ψ ∘ slideRecord t l (-(a*(W:ℤ))) ∘ D)) /
        ((shifts L).card:ℝ) := by
  let f := fun a : ℤ => fun ω => Φ (D ω)*Ψ (slideRecord t l (-(a*(W:ℤ))) (D ω))
  have h : ∀ a ∈ shifts L, Integrable (f a) P := fun a _ =>
    hp.mem.integrable_mul (hq.shifted hc t l (-(a*(W:ℤ)))).mem
  simp only [pairing,averageSlide,Function.comp_apply,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ h]

end SlideMean

section ChildSlidePair

include hc in
lemma RecordModel.inverse_pair (hp : RecordModel P ρ J D Φ X)
    (hs : h+l+d = s) (t : Time) (B : ℝ) (a : ℤ) :
    let Z := clippedChild P D Φ t s h l B
    pairing P (Φ ∘ slideRecord t s a ∘ D) (Z ∘ D) =
      pairing P (Φ ∘ D) (Z ∘ slideRecord (t+h) l (-a) ∘ D) := by
  subst s
  intro Z
  have hz := hp.center hc t h l d B
  exact ((hp.shifted hc t (h+l+d) a).pair hz).trans
    ((translate_pair hc X (keep_centered hc t h l d B X) a).trans
      (hp.pair (hz.shifted hc (t+h) l (-a))).symm)

end ChildSlidePair

section AverageDifference

include hc in
lemma RecordModel.average_error (hp : RecordModel P ρ J D Φ X)
    (hs : h+l+d = s) (t : Time) (B : ℝ) (W L : ℕ) :
    let Z := clippedChild P D Φ t s h l B
    let U := Φ ∘ D
    let Y := fun a : ℤ => Φ ∘ slideRecord t s (a*(W:ℤ)) ∘ D
    pairing P U (Z ∘ D)-pairing P U (averageSlide Z (t+h) l W L ∘ D) =
      (∑ a ∈ shifts L, pairing P (U-Y a) (Z ∘ D))/((shifts L).card:ℝ) := by
  subst s
  intro Z U Y
  have hz := hp.center hc t h l d B
  have he : ∀ a, pairing P (U-Y a) (Z ∘ D) =
      pairing P U (Z ∘ D) -
        pairing P U (Z ∘ slideRecord (t+h) l (-(a*(W:ℤ))) ∘ D) := by
    intro a
    exact (pairing_sub_left hp.mem (hp.shifted hc _ _ _).mem hz.mem).trans
      (congrArg (_ - ·) (hp.inverse_pair hc (h:=h) (l:=l) (d:=d) rfl t B (a*(W:ℤ))))
  have hm := hp.average_pair hc hz (t+h) l W L
  rw [hm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (shifts_pos L).ne']

end AverageDifference

section ChildModels

lemma RecordModel.slot (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (t : Time) (B : ℝ) :
    RecordModel P ρ J D (clippedChild P D Φ t s ((k:Time)*l) l B)
      (slotChild hc t l B n k X) := by
  rw [← hl,← sub_times hk l]
  exact hp.center hc _ _ _ _ _

lemma RecordModel.slot_energy (hp : RecordModel P ρ J D Φ X)
    (hb : 0 ≤ B)
    (hf : freshEnergy P D Φ (t+(k:Time)*l) l ≤ D₀*π*B^2) (n : ℕ) :
    ‖slotChild hc t l B n k X‖^2 ≤ D₀*π*B^2 :=
  (centered_small hc _ _ _ _ hb X).trans (hp.energy_cap hc _ hf)

include hc in
lemma RecordModel.slot_small (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (t : Time) (hb : 0 ≤ B)
    (W L : ℕ) :
    let h := (k:Time)*l
    let Z := clippedChild P D Φ t s h l B
    let V := averageSlide Z (t+h) l W L ∘ D
    MemLp (Z ∘ D) 2 P ∧ MemLp V 2 P ∧
      (∀ᵐ ω ∂P, |(Z ∘ D) ω| ≤ 2*B ∧ |V ω| ≤ 2*B) := by
  intro h Z V
  have hz := hp.slot hc hl hk t B
  have ha := clip_uniform P D Φ t s h l hb
  exact ⟨hz.mem,hz.average_two hc (t+h) l W L,Eventually.of_forall fun ω =>
    ⟨ha (D ω),slide_bound ha _ _ _ _ (D ω)⟩⟩

end ChildModels

section TranslatedFamilies

include hc in
lemma RecordModel.shift_bound (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hb : 0 ≤ B) (ha : 1 ≤ A) (hd : 0 < D₀)
    (hπ : 0 < π) (hs : (j:ℝ)*n*B^2 ≤ 4*A^4*S^2) (a : ℤ)
    (hf : ∀ i < j, ∀ k < n, freshEnergy P D Φ ((i:Time)*s+(k:Time)*l) l ≤ D₀*π*B^2)
    (he : (∑ i ∈ Finset.range j, ∫ ω,
      ((Φ ∘ D) ω-(Φ ∘ slideRecord ((i:Time)*s) s a ∘ D) ω)^2 ∂P) ≤
          D₀*A^(-(590:ℝ))*S^2*π) :
    across j n (fun i k =>
      |pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s a ∘ D))
       (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B ∘ D)|) ≤
        8*D₀*A^(-(290:ℝ))*S^2*π := by
  let Y := fun i : ℕ => X-translateL hc ((i:Time)*s) s a X
  let Z := fun i k : ℕ => slotChild hc ((i:Time)*s) l B n k X
  have hy : (∑ i ∈ Finset.range j, ‖Y i‖^2) ≤ D₀*A^(-(590:ℝ))*S^2*π := by
    refine le_trans (le_of_eq ?_) he
    exact Finset.sum_congr rfl fun i _ =>
      (hp.subtract (hp.shifted hc ((i:Time)*s) s a)).square.symm
  have hz : ∀ i < j, ∀ k < n, ‖Z i k‖^2 ≤ D₀*π*B^2 :=
    fun i hi k hk => hp.slot_energy hc hb (hf i hi k hk) n
  have hr := family_estimate Z Y (fun i _ _ h => center_orthogonal hc h _ _ _ _ _) hz hy
  refine Eq.trans_le ?_ (translation_price ha hd hπ hs hr)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  exact congrArg abs ((hp.subtract (hp.shifted hc ((i:Time)*s) s a)).pair
    (hp.slot hc hl (Finset.mem_range.mp hk) ((i:Time)*s) B))

end TranslatedFamilies

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
