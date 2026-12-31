/- Le Chen. Attained maxima under either restriction, including ties. -/
module

public import TetrominoDeposition.Sh.Slab.Trails
public import TetrominoDeposition.Sh.Slab.Time
public import TetrominoDeposition.Endgame.LocalWindow

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

lemma full_reward (hn : good n) :
    IsGreatest (total ρ X '' routes n (marks b) 0 s y) (run ρ n b 0 X s y) :=
  answer_max (flow_answer (reads_step ρ) hn (marks b) 0 X s y) hn.1

lemma attained (hn : good n) (hr : 0 ≤ r) :
    IsGreatest (total ρ X '' {p ∈ routes n (marks b) 0 s y | Within k y r p})
      (boxed ρ k y r n b s X) := by
  have hf : {p ∈ routes n (marks b) 0 s y | Within k y r p}.Finite :=
    (path_formula hn (marks b) 0 s bot_le y).1.subset fun _ h => h.1
  obtain ⟨l,d,hp,hk,_⟩ := stay_within (b := b) hn hr k s y
  obtain ⟨v,he,hm⟩ := Set.exists_max_image _ id (hf.image (total ρ X))
    ⟨_,(l,y,d),⟨hp,hk⟩,rfl⟩
  have hv : IsGreatest (total ρ X '' {p ∈ routes n (marks b) 0 s y | Within k y r p}) v :=
    ⟨he,fun p h => hm p h⟩
  rw [boxed,totals_eq,hv.csSup_eq]
  exact hv

lemma floor_bound (hn : good n) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    X y ≤ boxed ρ k y r n b s X := by
  obtain ⟨l,d,hp,hk,_⟩ := stay_within (b := b) hn hr k s y
  exact (le_add_of_nonneg_right (nonneg hρ l)).trans
    ((attained hn hr).2 ⟨(l,y,d),⟨hp,hk⟩,rfl⟩)

lemma start_of_path {p : Trail} (hp : p ∈ routes n (marks b) 0 s y)
    (h : Within .path y r p) : Within .start y r p := by
  change distance p.2.1 y ≤ r
  rw [path_start hp]
  exact h p.1 [] (List.append_nil _).symm

theorem maxima : BoxMaxima := by
  intro ρ hρ n hn b X s y r hr
  have h := full_reward (ρ := ρ) (b := b) (X := X) (s := s) (y := y) hn
  refine ⟨?_,?_,?_⟩
  · intro k
    have g := attained (ρ := ρ) (b := b) (k := k) (X := X) (s := s) (y := y) hn hr
    obtain ⟨p,⟨hp,_⟩,he⟩ := g.1
    have hle := h.2 ⟨p,hp,he⟩
    refine ⟨by rw [totals_eq]; exact g,floor_bound hn hρ hr,hle,?_⟩
    intro hne
    obtain ⟨u,hu,hu'⟩ := h.1
    have hw : Within k y r u := by
      by_contra hf
      exact hne (exit_iff.mpr ⟨u,hu,hu',hf⟩)
    exact hle.antisymm (g.2 ⟨u,⟨hu,hw⟩,hu'⟩)
  · obtain ⟨p,⟨hp,hw⟩,he⟩ :=
      (attained (ρ := ρ) (b := b) (X := X) (s := s) (y := y) (k := .path) hn hr).1
    exact (attained hn hr).2 ⟨p,⟨hp,start_of_path hp hw⟩,he⟩
  · rw [exit_iff,exit_iff]
    rintro ⟨p,hp,he,hw⟩
    exact ⟨p,hp,he,mt (start_of_path hp) hw⟩

end TetrominoDeposition.Sh.Slab
