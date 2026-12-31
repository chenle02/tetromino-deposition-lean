/- Le Chen. III.2, Chapter 20. Adapted from Ring.Join.Routes.glue_walk. Use V2 at the actual
cut and site for each step and concatenate its full word. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Rule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Graphical Cell Ring.Join Real

variable {f : AnchorPathRule} {v c C t₁ : ℝ} {B : ℝ → ℝ}

lemma realize_words {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (h : AnchorChosenPaths.{u} f v B C c t₁)
    {l top : Time} (hl : t₁ ≤ (l:ℝ)) {y : ℕ → ℝ} {x₀ : ℤ} {Ls : ℕ → ℝ}
    (m : ℕ) (hfit : ∑ _i ∈ Finset.range m, l ≤ top) :
    let F := fun _ : ℕ => readStep f l
    let ls := fun _ : ℕ => l
    ∀ᵐ q ∂P.prod coins, ∃ cs r, Route (N q.1) (marks full) (stepEnd top ls m) x₀
        (Ioc (stepEnd top ls m) top) cs (walkG F y x₀ Ls (cut top ls) m
          ((N q.1,marks full),q.2)).1 r ∧
      (∑ i ∈ Finset.range m, Ls i) - (walkG F y x₀ Ls (cut top ls) m
          ((N q.1,marks full),q.2)).2 ≤ (cs.length:ℝ) := by
  let F := fun _ : ℕ => readStep f l
  let ls := fun _ : ℕ => l
  let g := cut top ls
  let W (q : Ω × (ℕ → ℝ)) (k : ℕ) := walkG F y x₀ Ls g k ((N q.1,marks full),q.2)
  let w (q : Ω × (ℕ → ℝ)) (k : ℕ) (p : ℤ) (d : Bool) :=
    f l d (anchorSlab (N q.1) (g k) l p,bit (q.2 k))
  have ready : ∀ᵐ q ∂P.prod coins, ∀ (k : ℕ) (p : ℤ) (d : Bool),
      ∃ r, Route (N q.1) (marks full) (g k) p (Ioc (g k) (g k + l)) (w q k p d)
        (p + (w q k p d).sum) r := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun p => ?_
    have he := (h l hl).2 Ω P N hn (g k) p
    filter_upwards [(pick_law P k).quasiMeasurePreserving.ae he.1] with q hq d
    exact (hq d).1
  filter_upwards [ready] with q hq
  change ∃ cs r, Route (N q.1) (marks full) (stepEnd top ls m) x₀
    (Ioc (stepEnd top ls m) top) cs (W q m).1 r ∧
    (∑ i ∈ Finset.range m, Ls i) - (W q m).2 ≤ (cs.length:ℝ)
  induction m with
  | zero =>
    refine ⟨[],0,?_,by simp [W,walkG]⟩
    simp only [stepEnd,Finset.range_zero,Finset.sum_empty,tsub_zero,Ioc_self,W,walkG]
    exact Route.stop fun t ht => ht.elim
  | succ k ih =>
    have hfit' : ∑ _i ∈ Finset.range k, l ≤ top :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ k))) hfit
    obtain ⟨cs,r,hr,hw⟩ := ih hfit'
    let p := (W q k).1
    let d := decide ((p:ℝ) ≤ y k)
    obtain ⟨r',hr'⟩ := hq k p d
    have hend : stepEnd top ls (k+1) + l = stepEnd top ls k :=
      stepEnd_succ (ls := ls) hfit
    have hg : g k = stepEnd top ls (k+1) := rfl
    rw [hg,hend] at hr'
    have hle : stepEnd top ls (k+1) ≤ stepEnd top ls k := hend ▸ le_self_add
    have next : W q (k+1) = (p + (w q k p d).sum,
        (W q k).2 + max 0 (Ls k - ((w q k p d).length : ℝ))) := by
      simp only [W,walkG,stepOut,F,readStep_site,Int.cast_natCast]
      rfl
    rw [next]
    refine ⟨cs ++ w q k p d,r' + r,join_route hle tsub_le_self hr hr',?_⟩
    simp only [Finset.sum_range_succ,List.length_append,Nat.cast_add]
    linarith [le_max_right (0:ℝ) (Ls k - ((w q k p d).length:ℝ))]

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
