/- Le Chen. B2–B4. Bound every square segment by an ordinary graphical chain. -/
module

public import TetrominoDeposition.Sh.CutMass.Witness
public import TetrominoDeposition.Exchange.CutsSizes

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Search

open CuttingPlanarity

variable {m : Counts} {x : ℤ} {l : List Decision} {w : Set Time}

private lemma chain_list (ho : Ordered l)
    (h : ∀ d ∈ l, ∃ t ∈ w, d.post = post t ∧ |d.move| ≤ 1 ∧
      ring m (x + CuttingPlanarity.delta (past l (pre t))) t) :
    chain m 0 l.length x w ∧ |CuttingPlanarity.delta l| ≤ (l.length : ℤ) := by
  induction l generalizing x w with
  | nil => simp [chain,CuttingPlanarity.delta]
  | cons d l ih =>
    obtain ⟨ho,hl⟩ := List.pairwise_cons.mp ho
    obtain ⟨t,ht,he,hd,hr⟩ := h d List.mem_cons_self
    have hz : past (d::l) (pre t) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro e hem
      simp only [decide_eq_true_eq]
      have hlt : pre t < d.post := he.symm ▸ pre_lt_post _
      rcases List.mem_cons.mp hem with rfl|hem
      · exact hlt.not_ge
      · exact (hlt.trans (ho _ hem)).not_ge
    rw [hz,show CuttingPlanarity.delta [] = 0 by rfl,add_zero] at hr
    have hh : ∀ e ∈ l, ∃ u ∈ Ioo (0 : Time) t, e.post = post u ∧ |e.move| ≤ 1 ∧
        ring m (x + d.move + CuttingPlanarity.delta (past l (pre u))) u := by
      intro e hem
      obtain ⟨u,_,heu,hem',hu⟩ := h e (List.mem_cons_of_mem _ hem)
      have hlt := ho e hem
      rw [he,heu] at hlt
      have htu : -(t : ℝ) < -(u : ℝ) := by
        rcases Prod.Lex.toLex_lt_toLex.mp hlt with h'|⟨_,h'⟩
        · exact h'
        · exact (lt_irrefl _ h').elim
      have he' : d.post ≤ pre u := he.trans_le (Prod.Lex.toLex_le_toLex.mpr (.inl htu))
      refine ⟨u,⟨hu.1,(show (u : ℝ) < t from neg_lt_neg_iff.mp htu)⟩,heu,hem',?_⟩
      have eq : past (d::l) (pre u) = d :: past l (pre u) := by simp [past,he']
      rw [eq,show CuttingPlanarity.delta (d :: past l (pre u)) = d.move + CuttingPlanarity.delta (past l (pre u)) by
        simp [CuttingPlanarity.delta],← add_assoc] at hu
      exact hu
    obtain ⟨hc,hk⟩ := ih hl hh
    constructor
    · exact ⟨t,ht,0,by decide,by simpa,d.move,by rw [abs_le] at hd; rw [Finset.mem_Icc]; omega,
        by simpa using hc⟩
    · rw [show CuttingPlanarity.delta (d::l) = d.move + CuttingPlanarity.delta l by simp [CuttingPlanarity.delta],List.length_cons]
      push_cast
      rw [abs_le] at hd hk ⊢
      omega

lemma segment {T : Time} {a b : Layer} {p : History} (hm : good m)
    (ha : Span (pre T) a) (hb : Span a b) (hp : path m a b p) :
    chain m 0 p.steps.length p.start (Ioc 0 T) ∧ |(p.finish : ℝ) - p.start| ≤ pay p := by
  have h : ∀ d ∈ p.steps, ∃ t ∈ Ioc (0 : Time) T, d.post = post t ∧ |d.move| ≤ 1 ∧
      ring m (p.start + CuttingPlanarity.delta (past p.steps (pre t))) t := by
    intro d hd
    obtain ⟨t,ht,_,hr,he,hz⟩ := step_info hm.1 hb hp hd
    have ht' : -(T : ℝ) ≤ -(t : ℝ) := Prod.Lex.monotone_fst _ _ (ha.2.2.1.trans ht)
    refine ⟨t,⟨hr.1,(show (t : ℝ) ≤ T from neg_le_neg_iff.mp ht')⟩,he,?_,by rwa [← site_delta hp.1.2.2.2.1]⟩
    have hmove := (hp.1.2.2.2.2.1 d hd).1
    simp [Decision.Allowed,hz,(Cell.cell_data true).2.1] at hmove
    rw [abs_le]
    omega
  obtain ⟨hc,hd⟩ := chain_list hp.1.2.2.2.1 h
  refine ⟨hc,?_⟩
  rw [finish_delta hp.1,Int.cast_add,add_sub_cancel_left,pay]
  exact_mod_cast hd

end Search

end TetrominoDeposition.Sh.Cuts.Parts
