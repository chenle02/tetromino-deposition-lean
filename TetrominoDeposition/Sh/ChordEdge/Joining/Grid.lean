/-
Le Chen. P:sh-chord B2. Transfer frequent path successes to a single prescribed box. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Entropy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace Boxes
open Edge (row rev maxSum listOf signedBall)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}
  {Q : Measure Film} [IsProbabilityMeasure Q] {g : Ω → Film}

variable {F : ℤ → ℤ → ℝ}

/-- Every row is taken from a separate interval of the same duration.
There is no independence assertion between boxes on a given row. -/
lemma grid (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hr : 1 ≤ r)
    (hF : ∀ i, Monotone (F i)) (ha : 0 < a) (ha' : a ≤ 1) (hk : 1 ≤ k)
    (hw : AtLeast P (3/4) fun ω => ∃ x q, Chain (N ω) (B ω) t k x q ∧
      travel r k x ≤ D*k ∧
      a*k ≤ ∑ j ∈ Finset.range k, lit (F (x j - x (j+1)) (q j))) :
    AtLeast P (rare (budget D) a) fun ω =>
      ∃ y ∈ Icc 0 (⌊r⌋₊:ℤ), ∃ x q : ℤ,
        passage (N ω) (B ω) 0 t x y = ↑q ∧ 0 < F (x-y) q := by
  let V := field g t ⌊r⌋₊ 0 F 0
  let S := {ω | 0 < V ω}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (field_meas hg.measurable)
  have hp : rare (budget D) a ≤ P.real S := by
    by_contra! hs
    let H := fun (_ : ℕ) (j : ℤ) => read t ⌊r⌋₊ 0 F (start r j)
    let Z := rowOf g t k H
    have hi : iIndepFun (row Z) P := rowOf_indep hc hg t k
      (H:=H) (fun _ _ => read_meas _ _ _ _ _)
    have ht (i j) : P {ω | 0 < Z i j ω} ≤ ENNReal.ofReal (rare (budget D) a) := by
      have hd := read_law (t:=t) (m:=⌊r⌋₊) (a:=0) (F:=F) hc hg (rev k i) (start r j) 0
      refine (hd.measure_mem_eq (measurableSet_Ioi (a:=(0:ℝ)))).trans_le ?_
      change P S ≤ _
      rw [← ENNReal.ofReal_toReal (measure_ne_top P S)]
      exact ENNReal.ofReal_le_ofReal hs.le
    have hu := prescribed hi ht ha ha' hk
    let Bad := {ω | a*k ≤ maxSum (cells g t r k F lit) k (budget D*k) ω}
    have hsmall : P.real Bad ≤ 1/4 := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hw' : AtLeast P (3/4) (fun ω => ∀ x q, Chain (N ω) (B ω) t k x q →
        travel r k x ≤ D*k → (∑ j ∈ Finset.range k, lit (F (x j-x (j+1)) (q j))) < a*k) := by
      refine AtLeast.of_outer (S:=Bad) (hsmall.trans (by norm_num)) ?_
      filter_upwards [on_model hc hg he] with ω hω
      intro hn x q hx hd
      rw [← hω.2.1,← hω.2.2] at hx
      exact lt_of_not_ge fun h => hn (h.trans (list_dominates hω.1 hF lit_mono hr hx hd))
    obtain ⟨ω,⟨x,q,hx,hd,hl⟩,ht'⟩ := (hw.both hw' (c:=1/2) (by norm_num)).some (by norm_num)
    exact (ht' x q hx hd).not_ge hl
  refine AtLeast.of_outer (S:=Sᶜ) ?_ ?_
  · rw [probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left hp _
  filter_upwards [field_spec hc hg he t ⌊r⌋₊ 0 F 0] with ω hω
  intro hn
  have hv : 0 < V ω := of_not_not hn
  rcases hω.1 with hz | ⟨y,hy,x,q,hq,hf⟩
  · exact (hv.ne' hz).elim
  · exact ⟨y,by simpa using hy,x,q,hq,hf ▸ hv⟩

end TetrominoDeposition.Sh.ChordEdge.Joining
