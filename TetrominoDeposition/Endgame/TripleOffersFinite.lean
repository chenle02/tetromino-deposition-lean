/-
Le Chen. Finite maxima of spatial offers, including repeated sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

lemma finite_sup {ι Ω : Type} {I : Finset ι} (hI : I.Nonempty) (g : ι → Ω → ℝ)
    {p : (Ω → ℝ) → Prop} (hs : ∀ f, p f → ∀ h, p h → p (f ⊔ h))
    (hg : ∀ i ∈ I, p (g i)) : p (fun x => I.sup' hI fun i => g i x) := by
  have he : (fun x => I.sup' hI fun i => g i x) = I.sup' hI g := by
    funext x
    rw [Finset.sup'_apply]
  rw [he]
  exact Finset.sup'_induction hI g hs hg

lemma radius_mono {m k : ℕ} (h : m ≤ k) : Gaussian.radius m ⊆ Gaussian.radius k := by
  intro j hj
  simp only [Gaussian.radius, Finset.mem_Icc] at hj ⊢
  omega

lemma zero_in (m : ℕ) : (0 : ℤ) ∈ Gaussian.radius m :=
  Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- A function representable by a single nonempty set of spatial offers in U. -/
def IsOffer (U : Finset ℤ) (F : Profile ℝ → ℝ) : Prop :=
  ∃ (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ), I ⊆ U ∧ F = Gaussian.offered I hI f

variable {U : Finset ℤ} {F G : Profile ℝ → ℝ}

lemma IsOffer.site {j : ℤ} (hj : j ∈ U) (c : ℝ) :
    IsOffer U (fun X => X j + c) :=
  ⟨{j}, Finset.singleton_nonempty _, fun _ => c, Finset.singleton_subset_iff.mpr hj, rfl⟩

lemma IsOffer.add_const (h : IsOffer U F) (c : ℝ) :
    IsOffer U (fun X => F X + c) := by
  obtain ⟨I, hI, f, hsub, rfl⟩ := h
  refine ⟨I, hI, fun i => f i + c, hsub, ?_⟩
  funext X
  simp only [Gaussian.offered, Finset.sup'_add, add_assoc]

/-- At a site available to both competitors use the larger of the two offsets. -/
lemma IsOffer.sup (hF : IsOffer U F) (hG : IsOffer U G) : IsOffer U (F ⊔ G) := by
  obtain ⟨I, hI, f, hU, rfl⟩ := hF
  obtain ⟨J, hJ, g, hV, rfl⟩ := hG
  let k (i : ℤ) := if i ∈ I then (if i ∈ J then max (f i) (g i) else f i) else g i
  refine ⟨I ∪ J, hI.mono Finset.subset_union_left, k, Finset.union_subset hU hV, ?_⟩
  funext X
  apply eq_of_forall_ge_iff
  intro t
  simp only [Pi.sup_apply, sup_le_iff, Gaussian.offered, Finset.sup'_le_iff]
  constructor
  · rintro ⟨hf, hg⟩ i hi
    by_cases ha : i ∈ I
    · by_cases hb : i ∈ J
      · simp only [k, ite_eq_left ha, ite_eq_left hb, add_max, max_le_iff]
        exact ⟨hf i ha, hg i hb⟩
      · simpa only [k, ite_eq_left ha, ite_eq_right hb] using hf i ha
    · simpa only [k, ite_eq_right ha] using hg i ((Finset.mem_union.mp hi).resolve_left ha)
  · intro h
    constructor
    · intro i hi
      have ht := h i (Finset.mem_union_left _ hi)
      by_cases hj : i ∈ J
      · simp only [k, ite_eq_left hi, ite_eq_left hj, add_max, max_le_iff] at ht
        exact ht.1
      · simpa only [k, ite_eq_left hi, ite_eq_right hj] using ht
    · intro i hi
      have ht := h i (Finset.mem_union_right _ hi)
      by_cases hj : i ∈ I
      · simp only [k, ite_eq_left hj, ite_eq_left hi, add_max, max_le_iff] at ht
        exact ht.2
      · simpa only [k, ite_eq_right hj] using ht

lemma best_isOffer {r : ℕ} {a : Row} (ha : (sites r a).Nonempty)
    (hu : Gaussian.radius r ⊆ U) : IsOffer U (best r a) := by
  refine ⟨sites r a, ha, fun i => (a i).2, (Finset.filter_subset _ _).trans hu, ?_⟩
  funext X
  simp only [best, dite_eq_left ha]

end Offers

end TetrominoDeposition.Endgame
