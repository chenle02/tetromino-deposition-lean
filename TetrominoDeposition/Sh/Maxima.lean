/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Words

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

lemma reads_step (ρ : ℝ) : Reads (step ρ) := by
  intro g j hj h k eq
  exact reads_real g j hj _ _ fun c hc => by rw [eq c hc]

-- Adapt Cell.RealReader by shifting each non-stay input before the real row.
variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}
  {H : Ω → Profile ℝ}

lemma trunc_meas (ρ : ℝ) (hn : Measurable N) (hb : Measurable B)
    (hh : Measurable H) (s T : Time) (k : ℕ) (x : ℤ) (W : Ω → Set Time)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ W ω}) :
    Measurable fun ω => trunc (step ρ) (N ω) (B ω) s T (H ω) k x (W ω) := by
  induction k generalizing x W with
  | zero =>
    simp only [trunc]
    exact hh.eval
  | succ k ih =>
    simp only [trunc]
    refine measurable_pick (latest_measurable hn hb hw x) (fun p => ?_) hh.eval
    let V := fun ω c => trunc (step ρ) (N ω) (B ω) s T (H ω) k (p.1+c)
      (Ioo s (stamp (N ω) T p)) + if c = x-p.1 then 0 else ρ
    refine step_measurable (V := V) hb.eval (Measurable.of_eval fun c => ?_) hh.eval (x-p.1)
    refine Measurable.add ?_ measurable_const
    refine ih (p.1+c) (fun ω => Ioo s (stamp (N ω) T p)) fun q => ?_
    exact (measurableSet_lt measurable_const (stamp_measurable hn T q)).inter
      (measurableSet_lt (stamp_measurable hn T q) (stamp_measurable hn T p))

theorem causal (ρ : ℝ) : Causal (flow (step ρ)) := by
  intro s T x
  refine ⟨readAt (step ρ) s T x, ?_, fun _ _ _ => rfl⟩
  apply stable_measurable
  · intro k
    refine trunc_meas ρ measurable_fst.fst measurable_fst.snd measurable_snd
      s T k x (fun _ => Ioc s T) ?_
    exact fun p => stamp_measurable measurable_fst.fst T p measurableSet_Ioc
  · exact measurable_snd.eval

def total (ρ : ℝ) (h : Profile ℝ) (p : List ℤ × ℤ × ℤ) : ℝ :=
  h p.2.1 + reward ρ p.1

lemma total_extend (h : Profile ℝ) {i c : ℤ} {g : Mark} {a : Time}
    (l : Last n (marks b) y w a i g) (hc : c ∈ readers g) (p : List ℤ × ℤ × ℤ) :
    total ρ h (extend g (y-i) c p) =
    total ρ h p + (if c = y-i then 0 else ρ) + (weight g (y-i) c : ℝ) := by
  obtain ⟨hj,_⟩ := fits_launch (cell_fit b) l.fire l.hit hc
  rw [Finset.mem_singleton] at hj
  rw [hj,← l.fire.2]
  rw [← l.fire.2] at hc
  unfold marks at hc ⊢
  rw [(cell_data _).2.2 c hc]
  by_cases he : c = 0 <;> simp [total,Graphical.extend,reward,he] <;> ring

lemma answer_max {h : Profile ℝ} (hy : Answer (step ρ) n (marks b) s h y w v)
    (hn : regular n) : IsGreatest (total ρ h '' paths n (marks b) s y w) v := by
  induction hy with
  | leaf no =>
    rw [paths_leaf no]
    simp [total,reward]
  | @node y w a i g l V _ ih =>
    obtain ⟨⟨c,hc,he⟩,bound⟩ := real_row l.hit (fun c => V c + if c = y-i then 0 else ρ)
    constructor
    · obtain ⟨⟨cs,x,q⟩,hp,eq⟩ := (ih c hc).1
      refine ⟨extend g (y-i) c (cs,x,q), Route.step l.mem l.fire l.hit l.maximal hc hp,?_⟩
      rw [total_extend h l hc,eq]
      exact he
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨c,hc,q,hq,rfl⟩ := l.split_path hn hp
      rw [total_extend h l hc]
      exact le_trans (add_le_add_left (add_le_add_left ((ih c hc).2 (mem_image_of_mem _ hq)) _) _)
        (bound (mem_image_of_mem _ hc))

lemma run_max (hn : good n) (h : Profile ℝ) :
    IsGreatest {a | ∃ x v cs, moves ρ n b s y (Ioc s t) cs x v ∧ a = h x + v}
      (run ρ n b s h t y) := by
  have ha := answer_max (flow_answer (reads_step ρ) hn (marks b) s h t y) hn.1
  obtain ⟨⟨cs,x,q⟩,hp,eq⟩ := ha.1
  refine ⟨⟨x,_,cs,⟨⟨q,hp⟩,rfl⟩,eq.symm⟩,?_⟩
  rintro _ ⟨x,_,cs,⟨⟨q,hq⟩,rfl⟩,rfl⟩
  exact ha.2 ⟨(cs,x,q),hq,rfl⟩

theorem pathMaxima : PathMaxima := by
  intro ρ hρ
  refine ⟨causal ρ,?_⟩
  intro n hn b
  refine ⟨flow_evolves (reads_step ρ) hn _,?_⟩
  intro s t hst y
  refine ⟨?_,best_self hρ hn hst,fun _ => ⟨best_bot,fun _ => best_coe hn hst,
    best_instant hn⟩,run_max hn⟩
  apply (((path_formula hn (marks b) s t hst y).1).image fun p => p.2.1).subset
  intro x hx
  obtain ⟨_,_,cs,⟨q,h⟩,_⟩ := optimal hn hst hx
  exact ⟨(cs,x,q),h,rfl⟩

end TetrominoDeposition.Sh
