/-
Le Chen. Every entry of a regular record is read at its physical time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalScan

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma scan_iff (hn : regular n) (hw : ∀ u ∈ w, u ≤ t) :
    scan n b t y w cs x q ↔ Route n (marks b) 0 y w cs x q := by
  induction cs generalizing y w q with
  | nil =>
    rw [scan, row_none (b := b) hn hw]
    constructor
    · rintro ⟨rfl,rfl,ho⟩
      exact .stop ho
    · intro hp
      cases hp with
      | stop no => exact ⟨rfl,rfl,no⟩
  | cons a cs ih =>
    rw [scan]
    constructor
    · rintro ⟨j,hj,ha,h⟩
      have hl := latest_row (b := b) hn hw hj
      have hr := (ih (y := y+a) (w := Ioo 0 (arrival n y t j))
        (fun _ hv => hv.2.le.trans (hw _ hl.mem))).mp h
      have hp := Route.step hl.mem hl.fire hl.hit hl.maximal ha hr
      rwa [sub_self,add_sub_cancel] at hp
    · intro hp
      cases hp with
      | @step _ _ u i g _ _ _ l hu hf hj hm ha h =>
        have hi := hit_site hf hj
        subst i
        obtain ⟨j,hidx,he,hg⟩ := (fires_iff_index hn _ (hw _ hu) _).mp hf
        change cell (b (y,j)) = g at hg
        subst g
        rw [sub_self]
        have hl : latestRow n t y w j := by
          refine ⟨⟨hidx,by rwa [he]⟩,fun k hk => ?_⟩
          rw [he]
          exact hm _ hk.2 (cover_iff.mpr (arrival_spec hn hk.1).1)
        refine ⟨j,hl,ha,?_⟩
        rw [he,add_sub_cancel_left]
        exact (ih (w := Ioo 0 u) (fun _ hv => hv.2.le.trans (hw _ hu))).mpr h

lemma scan_local {n' : Counts} {b' : Bits}
    (he : ∀ a d : List ℤ, cs = a ++ d → n (y + a.sum) = n' (y + a.sum) ∧
      ∀ j, b (y + a.sum,j) = b' (y + a.sum,j)) :
    scan n b t y w cs x q ↔ scan n' b' t y w cs x q := by
  induction cs generalizing y w q with
  | nil =>
    have h := he [] [] rfl
    simp only [List.sum_nil, add_zero] at h
    simp only [scan,inRow,arrival,h.1]
  | cons a cs ih =>
    have h := he [] (a::cs) rfl
    simp only [List.sum_nil, add_zero] at h
    have h' (l m : List ℤ) (e : cs = l ++ m) := he (a::l) m (by rw [e,List.cons_append])
    simp only [List.sum_cons,← add_assoc] at h'
    rw [scan,scan]
    apply exists_congr
    intro j
    simp only [latestRow, inRow, arrival, h.1, h.2]
    exact and_congr_right fun _ => and_congr_right fun _ => ih h'

end TetrominoDeposition.Endgame
