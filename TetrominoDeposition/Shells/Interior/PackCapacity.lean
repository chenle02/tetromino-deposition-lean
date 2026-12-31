/-
Le Chen. Detect every possible meeting at a capacity vertex of the box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackRank
public import TetrominoDeposition.Shells.Interior.CertCompare
public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)
open Diameter (splice_required splice_before_lt_after)

variable {X : AxisZ} {J : Set ℤ} {p q : History} {a b : ℝ}

lemma post_vertex (hp : p.Across X none (before a) (after b)) (hj : p.Confined none J)
    {d : Decision} (hd : d ∈ p.steps) : Vertex a b J X d.post (p.site d.post) := by
  have hu := crossing_post hp hd
  refine ⟨hj _ ((crossing_on hp).mpr hu),.inr (.inr ?_)⟩
  obtain ⟨_,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨t,e,he,rfl,ht,_⟩ := splice_required.mp hr
  rw [ht] at hu hb
  have hs : p.site (before t) ∈ J :=
    hj _ ⟨.inl rfl,hc,(splice_before_lt_after t).le.trans hb⟩
  exact ⟨t,⟨time_mono hu.2.1,time_mono hu.2.2⟩,_,hs,e,he,.inr ht⟩

lemma apart_of_vertices (hp : p.Across X none (before a) (after b))
    (hq : q.Across X none (before a) (after b)) (hpJ : p.Confined none J)
    (hqJ : q.Confined none J)
    (h : ∀ c ∈ Icc (before a) (after b), Vertex a b J X c (p.site c) →
      p.site c ≠ q.site c) : p.Apart q none := by
  have hab : before a ≤ after b := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  apply (siteTest_apart hp hq).mp
  refine ⟨h _ ⟨le_rfl,hab⟩ ⟨hpJ _ ((crossing_on hp).mpr ⟨.inl rfl,le_rfl,hab⟩),.inl rfl⟩,
    fun _ hd => h _ (crossing_post hp hd).2 (post_vertex hp hpJ hd),?_⟩
  intro d hd he
  apply h _ (crossing_post hq hd).2 _ he
  rw [he]
  exact post_vertex hq hqJ hd

lemma Rank.same_index {ι : Type} [Fintype ι] {m : ι → ℝ} {f : ι → ℤ} {k : ℕ}
    {t : ℝ} {i j : Fin k} {x : ℤ}
    (hi : Rank m f (t+i) x) (hj : Rank m f (t+j) x)
    (hcap : (∑ l, if f l = x then m l else 0) ≤ 1) : i = j := by
  have hi' : (i:ℝ) < j+1 := by linarith only [hj.space hi hcap]
  have hj' : (j:ℝ) < i+1 := by linarith only [hi.space hj hcap]
  have h₁ : (i:ℕ) < j.val + 1 := by exact_mod_cast hi'
  have h₂ : (j:ℕ) < i.val + 1 := by exact_mod_cast hj'
  omega

end Pack

end TetrominoDeposition.Shells.Interior
