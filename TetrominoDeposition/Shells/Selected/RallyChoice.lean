/-
Le Chen. One finite search provides both extreme winners for every list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyOffers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T : ℝ}

lemma choices (hfin : FiniteSearch X) (hplan : Planarity X)
    (he : ∀ x : ℤ, ∃ p : History, slab 0 T X p ∧ p.start = x) : Choices T X := by
  intro m hm site r right
  have hs : {s | ∃ p, Scores (slab 0 T X) (Free site r) p s}.Finite := by
    apply (Set.finite_iUnion (fun i : Fin m =>
      (hfin none (before 0) (after (0+T)) (site i)).image (fun p => r i + p.reward))).subset
    rintro s ⟨p,hp⟩
    obtain ⟨hslab,i,hi,rfl⟩ := scored.mp hp
    exact Set.mem_iUnion.mpr ⟨i,p,⟨hslab,hi.symm⟩,rfl⟩
  have hw : {p | Winner (slab 0 T X) (Free site r) p}.Finite := by
    apply (Set.finite_iUnion (fun i : Fin m =>
      hfin none (before 0) (after (0+T)) (site i))).subset
    rintro p ⟨_,_,_,hp,_⟩
    obtain ⟨hslab,i,hi,_⟩ := scored.mp hp
    exact Set.mem_iUnion.mpr ⟨i,hslab,hi.symm⟩
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨p,hp,hi⟩ := he (site i)
  have hcost : Scores (slab 0 T X) (Free site r) p (r i + p.reward) :=
    scored.mpr ⟨hp,i,hi.symm,rfl⟩
  obtain ⟨z,hz,hmax⟩ :=
    hs.toFinset.exists_max_image id ⟨_,hs.mem_toFinset.mpr ⟨p,hcost⟩⟩
  have ha : Attained (slab 0 T X) (Free site r) :=
    ⟨z,maximum_iff.mpr ⟨hs.mem_toFinset.mp hz,
      fun q u hq => hmax u (hs.mem_toFinset.mpr ⟨q,hq⟩)⟩⟩
  exact ((hplan (before 0) (after (0+T))).2 right
    (fun x s => ∃ k, site k = x ∧ r k = s) (fun _ => ↑(0:ℝ))).1 ha hw

lemma cut_competitors (hcut : Cutting X) (ht : 0 < T) {U : ℝ} (hu : T < U)
    (he : ∀ x : ℤ, ∃ p : History, slab 0 U X p ∧ p.start = x) :
    ∀ x : ℤ, ∃ p : History, slab 0 T X p ∧ p.start = x := by
  intro x
  obtain ⟨p,hp,hx⟩ := he x
  rw [slab,zero_add] at hp
  have hw : p.Within (before 0) (after T) :=
    ⟨hp.2.1.le,Prod.Lex.le_iff.mpr (.inl ht),
      (show after T ≤ after U from Prod.Lex.le_iff.mpr (.inl hu)).trans_eq hp.2.2.symm⟩
  obtain ⟨hq,he',_⟩ := splice_restrict hcut hp.1 (.inl rfl) (.inr (.inl rfl)) hw
  refine ⟨_,by rw [slab,zero_add]; exact hq,?_⟩
  rw [he',← hp.2.1,← splice_start hcut hp.1,hx]

end Rally

end TetrominoDeposition.Shells.Selected
