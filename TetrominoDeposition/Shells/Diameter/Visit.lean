/-
Le Chen. One optimal history controls all the boxes with a lead. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.VisitFailure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {n : ℕ} {l : Layout n} {r : Fin n → ℝ}

lemma visit_scores (hfin : FiniteSearch X) :
    {s | ∃ p, Scores (slab F.a F.T X) (l.price r) p s}.Finite := by
  have hstart : ∃ x : Fin n → ℤ, ∀ i u v, l.admits i u v → u = x i := by
    cases l with
    | free site => exact ⟨site,fun _ _ _ h => Eq.symm h⟩
    | pairs ends => exact ⟨fun i => (ends i).1,fun _ _ _ h => (congrArg Prod.fst h).symm⟩
  obtain ⟨x,hx⟩ := hstart
  have h := Set.finite_iUnion (fun i : Fin n =>
    (hfin none (before F.a) (after (F.a+F.T)) (x i)).image (fun p => r i + p.reward))
  apply h.subset
  rintro s ⟨p,hp⟩
  obtain ⟨hslab,i,hi,rfl⟩ := scores_iff.mp hp
  exact Set.mem_iUnion.mpr ⟨i,p,⟨hslab,hx i _ _ hi⟩,rfl⟩

lemma visit_attained (hfin : FiniteSearch X)
    (he : ∃ p s, Scores (slab F.a F.T X) (l.price r) p s) :
    Attained (slab F.a F.T X) (l.price r) := by
  obtain ⟨p,s,hp⟩ := he
  have hs := visit_scores (F := F) (l := l) (r := r) hfin
  obtain ⟨z,hz,hm⟩ := hs.toFinset.exists_max_image id ⟨s,hs.mem_toFinset.mpr ⟨p,hp⟩⟩
  exact ⟨z,maximum_iff.mpr ⟨hs.mem_toFinset.mp hz,
    fun q u hq => hm u (hs.mem_toFinset.mpr ⟨q,hq⟩)⟩⟩

lemma lead_visits (hF : F.Ready) (hfin : FiniteSearch X) (hc : F.controlled (l.price r) X)
    (floor : Option ℝ) :
    ∃ J : Finset ℤ, J.card ≤ 10 ∧ ∀ j ∈ F.boxes, F.leads (l.price r) floor j X → j ∈ J := by
  by_cases he : ∃ p s, Scores (slab F.a F.T X) (l.price r) p s
  · obtain ⟨s,hm⟩ := visit_attained he (hfin := hfin)
    obtain ⟨⟨p,hp⟩,hmax⟩ := maximum_iff.mp hm
    have hr := hc p ((contender_at hm).mpr ⟨s,hp,by rw [sub_self]; exact hF.sB.le⟩)
    refine ⟨_,grid_near F.boxes (p.site F.c:ℝ) hF.visit_pos,?_⟩
    rintro j hj ⟨q,u,hq,hu⟩
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    by_contra hn
    have ha : Avoids (F.box j) p := by
      intro d hd hm' hd'
      change |(p.site d:ℝ)-j*F.R| ≤ 3*F.R at hd'
      have h := visit_radius hF hp.1 hr hd hm'
      apply hn
      rw [abs_le] at hd' h ⊢
      constructor <;> linarith only [h.1,h.2,hd'.1,hd'.2]
    linarith only [hu.2 p s hp ha,hmax q u hq,hF.sB,hF.visit_gap]
  · refine ⟨∅,by simp,?_⟩
    rintro _ _ ⟨p,s,hp,_⟩
    exact (he ⟨p,s,hp⟩).elim

end TetrominoDeposition.Shells.Diameter.Frame
