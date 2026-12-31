/-
Le Chen. Comparing the piece with its own pair. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylOffers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {m : ℕ} {a l b : ℝ} {X : AxisZ} {p : History}

lemma cyl_compete (hf : FiniteSearch X) {f : Price}
    (hl : ∃ (n : ℕ) (e : Fin n → ℤ × ℤ) (r : Fin n → ℝ), f = Pairs e r)
    {s : ℝ} (hp : Scores (slab a l X) f p s)
    (hc : ∀ q u, Scores (slab a l X) f q u → u ≤ s+b) :
    Contender (slab a l X) f b p := by
  obtain ⟨n,e,r,rfl⟩ := hl
  have hs : {z | ∃ q, Scores (slab a l X) (Pairs e r) q z}.Finite := by
    have H := Set.finite_iUnion fun i : Fin n =>
      (hf none (before a) (after (a+l)) (e i).1).image (fun q => r i + q.reward)
    apply H.subset
    rintro z ⟨q,hq,w,⟨i,hi,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,q,⟨hq,(congrArg Prod.fst hi).symm⟩,rfl⟩
  obtain ⟨z,hz,hm⟩ := hs.toFinset.exists_max_image id ⟨s,hs.mem_toFinset.mpr ⟨p,hp⟩⟩
  have ha := hs.mem_toFinset.mp hz
  have hz' : Maximum (slab a l X) (Pairs e r) ↑z :=
    maximum_iff.mpr ⟨ha,fun q u hq => hm u (hs.mem_toFinset.mpr ⟨q,hq⟩)⟩
  obtain ⟨q,hq⟩ := ha
  exact (contender_at hz').mpr ⟨s,hp,by linarith only [hc _ _ hq]⟩

lemma cyl_own (hf : FiniteSearch X) {f : Price} {y w : ℝ}
    (hp : Contender (slab a l X) f b p)
    (hi : p.start ∈ siteWindow y w) (hj : p.finish ∈ siteWindow y w) :
    Own a l y w b X p := by
  obtain ⟨_,⟨z,s,hz,⟨hs,r,hr,rfl⟩,rfl⟩,hb⟩ := hp
  let e : Fin 1 → ℤ × ℤ := fun _ => (p.start,p.finish)
  have ho : Scores (slab a l X) (Pairs e (fun _ => 0)) p (0+p.reward : ℝ) :=
    ⟨hs,0,⟨0,rfl,rfl⟩,rfl⟩
  refine ⟨hi,hj,cyl_compete hf ⟨_,e,_,rfl⟩ ho ?_⟩
  rintro q _ ⟨hq,u,⟨i,he,rfl⟩,rfl⟩
  have hs' : Scores (slab a l X) f q (r+q.reward) := by
    refine ⟨hq,r,?_,rfl⟩
    rwa [← show p.start = q.start from congrArg Prod.fst he,
      ← show p.finish = q.finish from congrArg Prod.snd he]
  linarith only [hb,(maximum_iff.mp hz).2 _ _ hs']

end TetrominoDeposition.Shells.Interior
