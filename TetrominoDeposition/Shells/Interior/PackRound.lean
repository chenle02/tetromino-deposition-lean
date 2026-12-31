/-
Le Chen. Round by induction over the finite set of decision layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackPosts

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)

variable {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History} {a b : Layer}
  {m : ι → ℝ}

lemma Strip.round_aux (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (T : Finset Layer) (hs : Strip X J p a b)
    (hT : ∀ c ∈ Ioc a b, Active p c → c ∈ T) : Round X J m p v a b := by
  induction T using Finset.strongInductionOn generalizing a b with | _ T ih
  rcases posts_or_single p a b with ⟨u,hu,w,hw,hu',hw',huw⟩ | ho
  · have hl := hs.layer hu'
    obtain ⟨h₁,h₂⟩ := hs.split hu hl
    refine hs.glue hc hm hl hu.1.le hu.2 ?_ ?_
    · refine ih _ (Finset.erase_ssubset (hT w hw hw')) h₁ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨(hh.2.trans_lt huw).ne,hT c ⟨hh.1,hh.2.trans hu.2⟩ ha⟩
    · refine ih _ (Finset.erase_ssubset (hT u hu hu')) h₂ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨hh.1.ne',hT c ⟨hu.1.trans hh.1,hh.2⟩ ha⟩
  · exact hs.single hx hc hm v ho

lemma Strip.round (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) : Round X J m p v a b := by
  let T := Finset.univ.biUnion fun i => ((p i).steps.map Decision.post).toFinset
  apply Strip.round_aux hx hc hm v T hs
  rintro c _ ⟨i,d,hd,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩

end Pack

end TetrominoDeposition.Shells.Interior
