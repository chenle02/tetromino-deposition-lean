/-
Le Chen. P:sh-chord A4a. Slides for marked anchor records. Book, Chapters 14 and 20. Adapted
from Cell/SubdivideSlide, RetainedSlide, SlidePair, CenterFamily, SignedFamily,
FamilyEstimate.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Clipping

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (ramp_pull across)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

section SubdivideSlide

lemma roll_late (s : Time) (z : ℤ) (f : Film) :
    late s (roll z f) = roll z (late s f) := by
  apply Subtype.ext
  rfl

lemma turn_attach (s : Time) (z : ℤ) (f g : Film) :
    turnEarly s z (attachFilm s f g) = attachFilm s (roll z f) g := by
  rw [turnEarly,late_attach,← attach_early s (roll _ _),← roll_early,
    early_attach,roll_early,attach_early]

lemma slide_attach (t s : Time) (z : ℤ) (f g v : Film) :
    slide t s z (attachFilm t f (attachFilm s g v)) =
      attachFilm t f (attachFilm s (roll z g) v) := by
  rw [slide,late_attach,turn_attach,← attach_early t (attachFilm _ _ _),
    early_attach,attach_early]

lemma slide_inverse (t s : Time) (z : ℤ) (f : Film) :
    slide t s (-z) (slide t s z f) = f := by
  rw [show slide t s z f = attachFilm t f
    (attachFilm s (roll z (late t f)) (late s (late t f))) from rfl,
    slide_attach,roll_sum,neg_add_cancel,roll_zero,attach_late,attach_late]

lemma slide_divide (t s d : Time) (z : ℤ) (f : Film) :
    slide t (s+d) z f = slide t s z (slide (t+s) d z f) := by
  have h : slide (t+s) d z f =
      attachFilm t f (attachFilm s (late t f) (turnEarly d z (late (t+s) f))) :=
    attach_refine _ _ _ _
  rw [h,slide_attach,slide,turnEarly,attach_refine,roll_late,late_add,
    ← late_add s d,late_add t s]
  rfl

end SubdivideSlide

section RetainedSlide

variable (hc : Inputs μ ρ frames labels)

lemma refresh_slid (t s : Time) (z : ℤ) (f g : Film) :
    refresh t s (slide t s z f) g = refresh t s f g := by
  rw [refresh,slide_late,← attach_early t (slide _ _ _ _),slide_early,attach_early]
  rfl

lemma fixed_slide {X : FilmL ρ} (hx : projectPiece hc t s X = X) (z : ℤ) :
    ⇑X ∘ slide t s z =ᵐ[ρ] ⇑X := by
  have he := proj_ae hc t s X
  rw [hx] at he
  filter_upwards [he,(slide_mp hc t s z).quasiMeasurePreserving.ae he] with f hf hg
  exact hg.trans ((show pieceAvg ρ t s X (slide t s z f) = pieceAvg ρ t s X f by
    simp only [pieceAvg,refresh_slid]).trans hf.symm)

lemma slide_divide_rev (t s d : Time) (z : ℤ) (f : Film) :
    slide (t+s) d z (slide t s z f) = slide t (s+d) z f := by
  have hm : early s (late t (slide t s z f)) = roll z (early s (late t f)) :=
    slide_middle _ _ _ _
  have hd : slide (t+s) d z (slide t s z f) =
      attachFilm (t+s) (slide t s z f) (turnEarly d z (late (t+s) (slide t s z f))) := rfl
  rw [hd,slide_late,attach_refine,← attach_early t (slide _ _ _ _),slide_early,
    attach_early,← attach_early s (late _ _),hm,roll_early,attach_early]
  rw [slide_divide,show slide (t+s) d z f =
    attachFilm t f (attachFilm s (late t f) (turnEarly d z (late (t+s) f))) from
      attach_refine _ _ _ _,slide_attach]

lemma retained_slide {X : FilmL ρ} (hx : keepOne hc t h l d X = X) (z : ℤ) :
    ⇑X ∘ slide t (h+l+d) z =ᵐ[ρ] ⇑X ∘ slide (t+h) l z := by
  have h₁ := keep_before hc t h l d X
  have h₂ := keep_after hc t h l d X
  rw [hx] at h₁ h₂
  rw [add_assoc t h l] at h₂
  have ha := slide_mp hc (t+h) l z
  have hb := slide_mp hc t (h+l) z
  filter_upwards [ha.quasiMeasurePreserving.ae (fixed_slide hc h₁ z),
    hb.quasiMeasurePreserving.ae (fixed_slide hc h₂ z)] with f hf hg
  simp only [Function.comp_apply] at hf hg ⊢
  rw [← slide_divide_rev,hg,slide_divide,hf]

end RetainedSlide

section SlidePair

variable (hc : Inputs μ ρ frames labels)

def translateL (hc : Inputs μ ρ frames labels) (t s : Time) (z : ℤ) (X : FilmL ρ) :=
  ((Lp.memLp X).comp_measurePreserving (slide_mp hc t s z)).toLp _

lemma translate_ae (t s : Time) (z : ℤ) (X : FilmL ρ) :
    ⇑(translateL hc t s z X) =ᵐ[ρ] ⇑X ∘ slide t s z := MemLp.coeFn_toLp _

lemma translate_pair (X : FilmL ρ) {Y : FilmL ρ} (hy : keepOne hc t h l d Y = Y) (z : ℤ) :
    inner ℝ (translateL hc t (h+l+d) z X) Y =
      inner ℝ X (translateL hc (t+h) l (-z) Y) := by
  let s := h+l+d
  have hi : Integrable (fun f => X f*translateL hc (t+h) l (-z) Y f) ρ :=
    (Lp.memLp X).integrable_mul (Lp.memLp _)
  have hm := slide_mp hc t s z
  rw [film_inner,film_inner]
  refine Eq.trans ?_ (ramp_pull hm hi.aemeasurable).integral_eq
  apply integral_congr_ae
  have he := (translate_ae hc (t+h) l (-z) Y).trans (retained_slide hc hy (-z)).symm
  filter_upwards [translate_ae hc t s z X,hm.quasiMeasurePreserving.ae he] with f hf hg
  exact congrArg₂ (· * ·) hf (hg.trans (congrArg (fun v => Y v)
    (slide_inverse t s z f))).symm

end SlidePair

section CenterFamily

variable (hc : Inputs μ ρ frames labels)

def slot (l : Time) (k : ℕ) := (k:Time)*l

def slotTail (l : Time) (n k : ℕ) := ((n-(k+1):ℕ):Time)*l

def slotChild (hc : Inputs μ ρ frames labels)
    (t l : Time) (B : ℝ) (n k : ℕ) (X : FilmL ρ) :=
  centeredChild hc t (slot l k) l (slotTail l n k) B X

lemma center_before (hk : k < j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    projectPiece hc (t+slot l k) l (slotChild hc t l B n j X) =
      slotChild hc t l B n j X := by
  have he := keep_before hc t (slot l j) l (slotTail l n j) (slotChild hc t l B n j X)
  unfold slotChild at he ⊢
  rw [keep_centered] at he
  refine fixed_enclosed hc le_self_add ?_ he
  have h : ((k+1:ℕ):Time)*l ≤ (j:Time)*l :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
  rw [add_assoc]
  exact add_le_add_right h t

lemma center_ordered (hk : k < j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    inner ℝ (slotChild hc t l B n k X) (slotChild hc t l B n j X) = 0 := by
  rw [← center_before hc hk t l B n X,← proj_symmetric,slotChild,centered_zero,
    inner_zero_left]

lemma center_orthogonal (hk : k ≠ j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    inner ℝ (slotChild hc t l B n k X) (slotChild hc t l B n j X) = 0 := by
  rcases lt_or_gt_of_ne hk with ht|ht
  · exact center_ordered hc ht _ _ _ _ _
  rw [real_inner_comm]
  exact center_ordered hc ht _ _ _ _ _

end CenterFamily

section SignedFamily

omit [IsProbabilityMeasure ρ] in
lemma family_square (Z : ℕ → FilmL ρ) (n : ℕ)
    (hz : ∀ k j, k ≠ j → inner ℝ (Z k) (Z j) = 0) :
    ‖∑ k ∈ Finset.range n, Z k‖^2 = ∑ k ∈ Finset.range n, ‖Z k‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem k hk _,real_inner_self_eq_norm_sq]
  exact fun j _ hj => hz k j hj.symm

omit [IsProbabilityMeasure ρ] in
lemma family_pair (Z : ℕ → FilmL ρ) (n : ℕ)
    (hz : ∀ k j, k ≠ j → inner ℝ (Z k) (Z j) = 0) (Y : FilmL ρ) :
    (∑ k ∈ Finset.range n, |inner ℝ Y (Z k)|)^2 ≤
      ‖Y‖^2*(∑ k ∈ Finset.range n, ‖Z k‖^2) := by
  let V := fun k => if 0 ≤ inner ℝ Y (Z k) then Z k else -Z k
  have hv : ∀ k j, k ≠ j → inner ℝ (V k) (V j) = 0 := by
    intro k j h
    unfold V
    split_ifs <;> simp [inner_neg_left,inner_neg_right,hz k j h]
  have hn : ∀ k, ‖V k‖ = ‖Z k‖ := fun k => by unfold V; split <;> simp
  have he : ∀ k, |inner ℝ Y (Z k)| = inner ℝ Y (V k) := by
    intro k
    unfold V
    split
    · exact abs_of_nonneg ‹_›
    next h => rw [inner_neg_right,abs_of_neg (lt_of_not_ge h)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm Y
    (∑ k ∈ Finset.range n, V k)) 2
  rw [sq_abs,mul_pow,family_square V n hv,inner_sum] at h
  simpa only [he,hn] using h

end SignedFamily

section FamilyEstimate

omit [IsProbabilityMeasure ρ] in
lemma family_estimate (Z : ℕ → ℕ → FilmL ρ) (Y : ℕ → FilmL ρ)
    (hz : ∀ i k r, k ≠ r → inner ℝ (Z i k) (Z i r) = 0)
    (hb : ∀ i < j, ∀ k < n, ‖Z i k‖^2 ≤ B) (he : (∑ i ∈ Finset.range j, ‖Y i‖^2) ≤ C) :
    (across j n fun i k => |inner ℝ (Y i) (Z i k)|)^2 ≤ C*((j:ℝ)*n*B) := by
  let E := fun i => ∑ k ∈ Finset.range n, ‖Z i k‖^2
  have hn : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ i ∈ Finset.range j, E i) ≤ (j:ℝ)*n*B := by
    have hu : (∑ i ∈ Finset.range j, E i) ≤
        ∑ _i ∈ Finset.range j, ∑ _k ∈ Finset.range n, B :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
        hb i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using hu
  have hp := show 0 ≤ C from le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) he
  refine le_trans ?_ (mul_le_mul he hs (Finset.sum_nonneg fun _ _ => hn _) hp)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
    (fun i _ => hn i) (fun i _ => family_pair (Z i) n (hz i) (Y i))

end FamilyEstimate

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
