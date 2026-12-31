/-
Le Chen. Recover the physical time at a specified prefix. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma prefix_aux (hp : Route n (marks b) 0 y w cs x q)
    (hpos : ∀ t ∈ w, 0 < t) (hdown : ∀ t ∈ w, Ioc 0 t ⊆ w) :
    ∀ a d : List ℤ, cs = a ++ d →
      ∃ r l h, (r = 0 ∨ r ∈ w) ∧
        Route n (marks b) r y (w ∩ Ioi r) a (y + a.sum) l ∧
        Route n (marks b) 0 (y + a.sum) (Ioc 0 r) d x h ∧ q = h + l := by
  induction hp with
  | @stop y w no =>
    rintro a d he
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    simp only [List.sum_nil,add_zero]
    exact ⟨0,0,0,.inl rfl,.stop (fun v hv => no v hv.1),
      .stop (fun _ hv => (hv.1.not_ge hv.2).elim),rfl⟩
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    have h := hpos u hu
    intro js d he
    cases js with
    | nil =>
      simp only [List.nil_append] at he
      subst d
      simp only [List.sum_nil,add_zero]
      exact ⟨u,0,_,.inr hu,.stop (fun v hv hc => (last v hv.1 hc).not_gt hv.2),
        .step ⟨h,le_rfl⟩ fire hit (fun v hv => last v (hdown u hu hv)) read tail,
        (add_zero _).symm⟩
    | cons j a =>
      obtain ⟨rfl,hrest⟩ := List.cons.inj he
      obtain ⟨r,l,f,hr,hl,hf,hq⟩ := ih (fun _ hv => hv.1)
        (fun _ hv _ ha => ⟨ha.1,ha.2.trans_lt hv.2⟩) a d hrest
      have hru : r < u := hr.elim (fun e => e.trans_lt h) fun hv => hv.2
      have eq : Ioo 0 u ∩ Ioi r = Ioo r u :=
        Set.ext fun _ => ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨(bot_le).trans_lt p.1,p.2⟩,p.1⟩⟩
      rw [eq] at hl
      have hx : y + (c :: a).sum = i + c + a.sum := by
        rw [List.sum_cons, add_assoc, hit_site fire hit]
      rw [hx]
      refine ⟨r,_,f,hr.imp_right (fun hv => hdown u hu ⟨hv.1,hv.2.le⟩),
        .step ⟨hu,hru⟩ fire hit (fun v hv => last v hv.1) read hl,hf,by omega⟩

lemma prefix_time (hp : Route n (marks b) 0 y (Ioc 0 s) cs x q)
    (a d : List ℤ) (he : cs = a ++ d) :
    ∃ r l h, r ≤ s ∧
      Route n (marks b) r y (Ioc r s) a (y + a.sum) l ∧
      Route n (marks b) 0 (y + a.sum) (Ioc 0 r) d x h ∧ q = h + l := by
  obtain ⟨r,l,h,hr,hl,hh,hq⟩ := prefix_aux hp (fun _ hv => hv.1)
    (fun _ hv _ hu => ⟨hu.1,hu.2.trans hv.2⟩) a d he
  have eq : Ioc 0 s ∩ Ioi r = Ioc r s :=
    Set.ext fun _ => ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨(bot_le).trans_lt p.1,p.2⟩,p.1⟩⟩
  exact ⟨r,l,h,hr.elim (fun e => e.trans_le (bot_le)) (fun hv => hv.2),eq ▸ hl,hh,hq⟩

end TetrominoDeposition.Endgame
