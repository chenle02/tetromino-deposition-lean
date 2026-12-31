/-
Le Chen. L:attractive, Book, Chapter 2.
-/
module

public import TetrominoDeposition.Later.Basic.Target
import TetrominoDeposition.Graphical.Paths

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Basic

open Graphical

/-- Compare at a route attaining the first output. Its input column
may depend on the profiles, the time interval and the output column. -/
theorem attractive : Attractive := by
  intro n hn b s t hst U
  have diff (f g : Profile ℕ) (x : ℤ) :
      ∃ y, (U f x : ℤ) - U g x ≤ (f y : ℤ) - g y := by
    have hm := (path_formula hn b s t hst x).2.1
    obtain ⟨p, hp, he⟩ := (hm f).1
    have hg := (hm g).2 (Set.mem_image_of_mem _ hp)
    change (f p.2.1 : ℤ) + p.2.2 = U f x at he
    change (g p.2.1 : ℤ) + p.2.2 ≤ U g x at hg
    exact ⟨p.2.1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h k hk x
    obtain ⟨y, hy⟩ := diff h k x
    have hi : (h y : ℤ) ≤ k y := Int.ofNat_le.mpr (hk y)
    exact Int.ofNat_le.mp (sub_nonpos.mp (hy.trans (sub_nonpos.mpr hi)))
  · intro h d hd x
    let k : Profile ℕ := fun y => ((h y : ℤ) + d).toNat
    have shift (y : ℤ) : (k y : ℤ) = (h y : ℤ) + d := Int.toNat_of_nonneg (hd y)
    change (U k x : ℤ) = (U h x : ℤ) + d
    obtain ⟨y, hy⟩ := diff k h x
    obtain ⟨z, hz⟩ := diff h k x
    rw [shift y] at hy
    rw [shift z] at hz
    omega
  · intro h k δ hk x
    obtain ⟨y, hy⟩ := diff h k x
    obtain ⟨z, hz⟩ := diff k h x
    refine abs_sub_le_iff.mpr ⟨le_trans ?_ (abs_sub_le_iff.mp (hk y)).1,
      le_trans ?_ (abs_sub_le_iff.mp (hk z)).2⟩
    · exact_mod_cast hy
    · exact_mod_cast hz

end TetrominoDeposition.Later.Basic
