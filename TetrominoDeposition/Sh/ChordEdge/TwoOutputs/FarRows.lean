/- Le Chen. P:sh-chord B4. Cutting a general marked catalogue to
rows around an output, and independence for disjoint cuts. -/
module

public import TetrominoDeposition.Cell.Edge.Separated
public import TetrominoDeposition.Cell.Regroup
public import TetrominoDeposition.Cell.JointRows
public import TetrominoDeposition.Cell.ScoreReader
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

open Cell

abbrev SiteRow := (Time → ℕ) × (ℕ → Mark)

def rows (N : Ω → Counts) (B : Ω → Marks) (z : ℤ) (ω : Ω) : SiteRow :=
  (N ω z,fun k => B ω (z,k))

omit [IsProbabilityMeasure P] in
lemma rows_meas (hc : Inputs μ P N B) (z : ℤ) : Measurable (rows N B z) :=
  hc.1.1.eval.prodMk (Measurable.of_eval fun _ => hc.2.1.eval)

lemma rows_iIndep (hc : Inputs μ P N B) : iIndepFun (rows N B) P := by
  let R := fun b : Marks => fun z : ℤ => fun k : ℕ => b (z,k)
  have hm : Measurable R := Measurable.of_eval fun z =>
    Measurable.of_eval fun k => measurable_pi_apply (z,k)
  have hi : iIndepFun (fun z ω => R (B ω) z) P := by
    refine regroup hc.2.1 hc.2.2.2.1 (K := fun _ : ℤ => ℕ) Prod.mk ?_
    rintro ⟨i,k⟩ ⟨j,l⟩ (he : (i,k) = (j,l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  exact join_rows hc.1.1 (hm.comp hc.2.1) hc.1.2.2.1 hi
    (hc.2.2.1.comp measurable_id hm)

open Classical in
def clearOutside (S : Set ℤ) (x : S → SiteRow) : Counts × Marks :=
  (fun z => if hz : z ∈ S then (x ⟨z,hz⟩).1 else 0,
   fun p => if hz : p.1 ∈ S then (x ⟨p.1,hz⟩).2 p.2 else cell false)

lemma clearOutside_meas (S : Set ℤ) : Measurable (clearOutside S) := by
  classical
  refine Measurable.prodMk (Measurable.of_eval fun z => ?_) (Measurable.of_eval fun p => ?_)
  · by_cases hz : z ∈ S
    · simp only [hz,↓reduceDIte]
      exact (measurable_pi_apply (⟨z,hz⟩ : S)).fst
    · simp only [hz,↓reduceDIte]
      exact measurable_const
  · by_cases hz : p.1 ∈ S
    · simp only [hz,↓reduceDIte]
      exact (measurable_pi_apply (⟨p.1,hz⟩ : S)).snd.eval
    · simp only [hz,↓reduceDIte]
      exact measurable_const

def restrictRows (S : Set ℤ) (n : Counts) (b : Marks) : Counts × Marks :=
  clearOutside S (fun z => (n z,fun k => b (z,k)))

omit [IsProbabilityMeasure P] in
lemma restrictRows_meas (hc : Inputs μ P N B) (S : Set ℤ) :
    Measurable (fun ω => restrictRows S (N ω) (B ω)) :=
  (clearOutside_meas S).comp (Measurable.of_eval fun z => rows_meas hc z)

lemma restrictRows_indep (hc : Inputs μ P N B) {S S' : Set ℤ} (h : Disjoint S S') :
    IndepFun (fun ω => restrictRows S (N ω) (B ω))
      (fun ω => restrictRows S' (N ω) (B ω)) P :=
  ((rows_iIndep hc).indepFun_set S S' h (rows_meas hc)).comp
    (clearOutside_meas S) (clearOutside_meas S')

open Classical in
lemma restrictRows_counts (S : Set ℤ) (n : Counts) (b : Marks) (z : ℤ) :
    (restrictRows S n b).1 z = if z ∈ S then n z else 0 := by
  by_cases hz : z ∈ S <;> simp [restrictRows,clearOutside,hz]

lemma restrictRows_good (S : Set ℤ) {n : Counts} (b : Marks) (hn : good n) :
    good (restrictRows S n b).1 := by
  classical
  have hin {z : ℤ} {u : Time} (h : ring (restrictRows S n b).1 z u) : z ∈ S := by
    by_contra hz
    rw [ring,restrictRows_counts,ite_eq_right hz] at h
    exact absurd h.2 (by simp)
  have hr : ∀ z u, ring (restrictRows S n b).1 z u → ring n z u := by
    intro z u h
    have hz := hin h
    rwa [ring,restrictRows_counts,ite_eq_left hz] at h
  refine ⟨fun z => ?_,fun s t hst x => ?_⟩
  · obtain ⟨h0,hm,hc,hf,hj⟩ := hn.1 z
    refine ⟨?_,?_,?_,fun T => (hf T).subset fun u hu => ⟨hu.1,hr _ _ hu.2⟩,?_⟩
    · rw [restrictRows_counts]; split <;> [exact h0;rfl]
    · rw [restrictRows_counts]; split <;> [exact hm;exact monotone_const]
    · rw [restrictRows_counts]; split <;> [exact hc;exact IsCadlag.const]
    intro t ht
    obtain ⟨he,ho⟩ := hj t (hr _ _ ht)
    rw [restrictRows_counts,ite_eq_left (hin ht)]
    refine ⟨he,fun z' hz' => ?_⟩
    rw [restrictRows_counts]
    split
    · exact ho z' hz'
    · rw [Edge.leftLim_zero]; rfl
  · obtain ⟨k,hk⟩ := hn.2 s t hst x
    exact ⟨k,fun h => hk (Edge.chain_mono hr h)⟩

/-- A measurable realization of the score on the full catalogue space. -/
def readFlat (t : Time) (a : ℤ) (w : Counts × Marks) : ℝ :=
  (readScores w a (initialWindow t) .output 0).1

lemma readFlat_meas (t : Time) (a : ℤ) : Measurable (readFlat t a) :=
  (observe_meas .output 0 t a).fst.comp scores_meas

lemma readFlat_local {n : Counts} {b : Marks} {a : ℤ} {k : ℕ} {t : Time} (hn : good n)
    (hd : ¬ chain n 0 (k+1) a (Ioc 0 t)) :
    readFlat t a (n,b) = readFlat t a (restrictRows (Edge.ballRows a k) n b) := by
  classical
  let S := Edge.ballRows a k
  let w := restrictRows S n b
  have hg : good w.1 := restrictRows_good S b hn
  have hrow : ∀ z : ℤ, |z - a| ≤ 4*k+4 → n z = w.1 z ∧ ∀ i : ℕ, b (z,i) = w.2 (z,i) := by
    intro z hz
    have h : z ∈ S := hz
    simp [w,restrictRows,clearOutside,h]
  have he : choices n b a (initialWindow t) .output =
      choices w.1 w.2 a (initialWindow t) .output := by
    ext p
    change passage n b 0 t (a+p.1) a = ↑p.2 ↔ passage w.1 w.2 0 t (a+p.1) a = ↑p.2
    rw [Edge.passage_local hn hg hrow hd]
  change (chooseScore (tested (n,b) a (initialWindow t) .output) .output 0).1 =
    (chooseScore (tested (w.1,w.2) a (initialWindow t) .output) .output 0).1
  rw [tested_eq hn,tested_eq hg,he]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
