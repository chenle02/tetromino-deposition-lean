/-
Le Chen. Joint measurable comparison on two different stored axes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertCompare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (Action Script readDecision read_post LayerRead layer_const)
open Graphical (test_forall test_const test_imp)

variable {Ω : Type} [MeasurableSpace Ω] {X Y W : Ω → AxisZ} {c : AxisZ → Layer}

private lemma cross_length_meas (hX : Measurable X) (hY : Measurable Y)
    (hc : LayerRead c) (l : List Action) :
    Measurable (fun z =>
      ((l.map (readDecision (X z))).takeWhile (fun d => decide (d.post ≤ c (Y z)))).length) := by
  induction l with
  | nil => exact measurable_const
  | cons e l ih =>
    have he := read_post e
    have ht : MeasurableSet {z | (readDecision (X z) e).post ≤ c (Y z)} := by
      simp only [Prod.Lex.le_iff,ofPred_or,ofPred_and]
      exact (measurableSet_lt (he.1.comp hX) (hc.1.comp hY)).union
        ((measurableSet_eq_fun (he.1.comp hX) (hc.1.comp hY)).inter
          (measurableSet_le (he.2.comp hX) (hc.2.comp hY)))
    let k := fun z => ((l.map (readDecision (X z))).takeWhile
      (fun d => decide (d.post ≤ c (Y z)))).length
    have hm : Measurable (fun z =>
        if (readDecision (X z) e).post ≤ c (Y z) then k z + 1 else 0) :=
      Measurable.ite ht ((measurable_of_countable Nat.succ).comp ih) measurable_const
    convert! hm using 1
    funext z
    by_cases h : (readDecision (X z) e).post ≤ c (Y z) <;> simp [h,k]

lemma script_site_meas (hX : Measurable X) (hY : Measurable Y) (hc : LayerRead c)
    (a b : ℝ) (i : Script) :
    Measurable (fun z => (scriptBand a b i (X z)).site (c (Y z))) := by
  have he (x : AxisZ) : (scriptBand a b i x).word = i.2.map Prod.snd := by
    rw [History.word,scriptBand,Diameter.readHistory]
    exact List.map_map
  simp only [History.site,he]
  exact (measurable_of_countable (Cell.tracedSites (i.2.map Prod.snd) i.1)).comp
    (cross_length_meas hX hY hc i.2)

lemma siteTest_meas (hX : Measurable X) (hY : Measurable Y)
    (R : ℤ → ℤ → Prop) (a b : ℝ) (i j : Script) :
    MeasurableSet {z | SiteTest R a (scriptBand a b i (X z)) (scriptBand a b j (Y z))} := by
  have ht (W : Ω → AxisZ) (hW : Measurable W) (c : AxisZ → Layer) (hc : LayerRead c) :
      MeasurableSet {z | R ((scriptBand a b i (X z)).site (c (W z)))
        ((scriptBand a b j (Y z)).site (c (W z)))} :=
    (Set.to_countable {u : ℤ × ℤ | R u.1 u.2}).measurableSet.preimage
      ((script_site_meas hX hW hc a b i).prodMk (script_site_meas hY hW hc a b j))
  have hd (W : Ω → AxisZ) (hW : Measurable W) (l : Script) :
      MeasurableSet {z | ∀ d ∈ (scriptBand a b l (W z)).steps,
        R ((scriptBand a b i (X z)).site d.post) ((scriptBand a b j (Y z)).site d.post)} := by
    simp only [scriptBand,Diameter.readHistory,List.forall_mem_map]
    exact test_forall fun e => test_imp (test_const (e ∈ l.2)) (ht _ hW _ (read_post e))
  exact (ht _ hX _ (layer_const (before a))).inter ((hd _ hX i).inter (hd _ hY j))

end TetrominoDeposition.Shells.Interior
