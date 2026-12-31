/-
Le Chen. Cut just outside the first and last added launches used. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcExtra

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

variable {X Y : AxisZ} {u b y W : ℝ}

lemma exc_decompose (hy : Cutting Y) (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W)
    {p : History} (hp : p.Valid Y none) :
    p.Valid X none ∨ ∃ a c, IsLayer none a ∧ IsLayer none c ∧ p.Within a c ∧
      before u ≤ a ∧ c ≤ after (u+b) ∧
      p.site a ∈ siteWindow y (W+1) ∧ p.site c ∈ siteWindow y (W+1) ∧
      (p.restrict p.first a).Valid X none ∧ (p.restrict c p.last).Valid X none := by
  by_cases he : (Exc.extra X Y p).Nonempty
  · obtain ⟨s,hs⟩ := Exc.lower (Exc.extra_finite hp X) he
    obtain ⟨t,ht⟩ := Exc.upper (Exc.extra_finite hp X) he
    have hst := (Selected.before_mono (hs.2 ht.1)).trans (splice_before_lt_after t).le
    have ha : IsLayer none (before s) := .inl rfl
    have hc : IsLayer none (after t) := .inr (.inl rfl)
    have hl := hs.1.1
    have hr := ht.1.2.1
    obtain ⟨h₁,h₂,_⟩ := Exc.added_sites hy hn hp hs.1
    obtain ⟨h₃,_,h₄⟩ := Exc.added_sites hy hn hp ht.1
    refine .inr ⟨_,_,ha,hc,⟨hl,hst,hr⟩,Selected.before_mono h₁.1.le,
      Selected.after_mono h₃.2.le,h₂,h₄,?_,?_⟩
    · exact Exc.old_cut hy hm hp hp.1 ha ⟨le_rfl,hl,hst.trans hr⟩ fun _ h _ h' =>
        (Interior.cert_after_le_before.mp h').not_ge (hs.2 h)
    · exact Exc.old_cut hy hm hp hc hp.2.1 ⟨hl.trans hst,hr,le_rfl⟩ fun _ h h' _ =>
        (Interior.cert_after_le_before.mp h').not_ge (ht.2 h)
  · exact Or.inl (Exc.old_of_empty hm hp he)

end TetrominoDeposition.Shells.Count
