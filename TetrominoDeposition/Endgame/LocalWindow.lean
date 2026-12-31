/-
Le Chen. The unrestricted and two restricted maxima. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma full_max (hn : good n) (b : Bits) (s : Time) (y : ℤ) (X : Profile ℝ) :
    IsGreatest (Endgame.offer X '' routes n (marks b) 0 s y) (height n b s y X) :=
  profile_max hn X

lemma limited_max (hn : good n) (hr : 0 ≤ r) (k : Cut) (s : Time) (y : ℤ) (X : Profile ℝ) :
    IsGreatest (Endgame.offer X '' {p ∈ routes n (marks b) 0 s y | Within k y r p})
      (limited k y r n b s X) := by
  have h := (path_formula hn (marks b) 0 s (bot_le) y).1
  have hf : {p ∈ routes n (marks b) 0 s y | Within k y r p}.Finite :=
    h.subset fun _ hp => hp.1
  obtain ⟨l,d,hp,hk,-⟩ := stay_within (b := b) hn hr k s y
  obtain ⟨v,he,hm⟩ := Set.exists_max_image _ id (hf.image (Endgame.offer X))
    ⟨_,(l,y,d),⟨hp,hk⟩,rfl⟩
  have hv : IsGreatest (Endgame.offer X '' {p ∈ routes n (marks b) 0 s y | Within k y r p}) v :=
    ⟨he, fun p h => hm p h⟩
  unfold limited
  rw [hv.csSup_eq]
  exact hv

lemma limited_stay (hn : good n) (hr : 0 ≤ r) :
    X y ≤ limited k y r n b s X := by
  obtain ⟨l,d,hp,hk,hd⟩ := stay_within (b := b) hn hr k s y
  have h := (limited_max (b := b) hn hr k s y X).2
    (mem_image_of_mem _ (show (l,y,d) ∈ {p ∈ routes n (marks b) 0 s y | Within k y r p}
      from ⟨hp,hk⟩))
  exact (le_add_of_nonneg_right (show (0:ℝ) ≤ d by exact_mod_cast hd)).trans h

lemma limited_le (hn : good n) (hr : 0 ≤ r) :
    limited k y r n b s X ≤ height n b s y X := by
  obtain ⟨p,⟨hp,-⟩,he⟩ := (limited_max (b := b) hn hr k s y X).1
  rw [← he]
  exact (full_max hn b s y X).2 (mem_image_of_mem _ hp)

lemma limited_eq (hn : good n) (hr : 0 ≤ r) (hm : ¬ missed k y r n b s X) :
    limited k y r n b s X = height n b s y X := by
  refine (limited_le hn hr).antisymm ?_
  obtain ⟨p,hp,he⟩ := (full_max hn b s y X).1
  have hk : Within k y r p := Classical.byContradiction fun h => hm ⟨p,hp,he,h⟩
  exact (limited_max (b := b) hn hr k s y X).2 ⟨p,⟨hp,hk⟩,he⟩

lemma height_mono (hn : good n) (hst : s ≤ t) : height n b s y X ≤ height n b t y X := by
  obtain ⟨⟨cs,i,a⟩,hp,he⟩ := (full_max hn b s y X).1
  obtain ⟨l,d,hl,hd⟩ := self_route (flow_answer reads_raise hn (marks b) s 0 t y)
  have hm := (full_max hn b t y X).2 ⟨(l ++ cs,i,a+d),join_route (bot_le) hst hl hp,rfl⟩
  rw [← he]
  simp only [Endgame.offer,Int.cast_add] at hm ⊢
  linarith only [hm,show (0:ℝ) ≤ d by exact_mod_cast hd]

end TetrominoDeposition.Endgame
