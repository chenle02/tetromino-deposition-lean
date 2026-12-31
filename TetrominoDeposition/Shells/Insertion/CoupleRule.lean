/-
Le Chen. S6 insertion. A measurable rule of additions on all inputs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CoupleSeed
public import TetrominoDeposition.Shells.Insertion.CoupleDecode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

def joined (b : Band) (k : Rule) (w : Code × unitInterval) :=
  fuse b w.1 (k.sample w.1 w.2)

structure Realizes (ν : Measure Code) (r : Request) (k : Rule) : Prop where
  markov : IsMarkovKernel k.add
  measurable : Measurable (uncurry k.sample)
  law : ∀ x, volume.map (k.sample x) = k.add x
  fresh : ∀ x u, Fresh r.band x (k.sample x u)
  result : (ν.prod volume).map (joined r.band k) = ProbabilityTheory.cond ν r.event

lemma Realizes.joined_meas {ν : Measure Code} {r : Request} {k : Rule}
    (h : Realizes ν r k) : Measurable (joined r.band k) :=
  (fuse_meas _).comp (measurable_fst.prodMk h.measurable)

lemma holds_meas (t : ℝ) (z : Tag) : MeasurableSet {d | Holds d t z} :=
  Graphical.test_exists fun i => (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun (read_point_meas i) measurable_const)

lemma fresh_meas (b : Band) (x : Code) : MeasurableSet {d | Fresh b x d} := by
  have he : {d | Fresh b x d} = {d | Proper b d ∧ (¬ Proper b x → d = emptyCode) ∧
      ∀ i < x.1, ∀ w, ¬ Holds d (x.2 i).1 w} := by
    ext d
    simp only [mem_ofPred_eq,Fresh]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
    · exact fun h i hi w => h _ (x.2 i).2 w ⟨i,hi,rfl⟩
    · rintro h t z w ⟨i,hi,hx⟩
      simpa only [hx] using h i hi w
  rw [he]
  have hm : MeasurableSet {d : Code | ¬ Proper b x → d = emptyCode} :=
    Graphical.test_imp (Graphical.test_const (¬ Proper b x)) (measurableSet_singleton emptyCode)
  have hn : MeasurableSet {d : Code | ∀ i < x.1, ∀ w, ¬ Holds d (x.2 i).1 w} :=
    Graphical.test_forall fun i => Graphical.test_imp (Graphical.test_const (i < x.1))
      (Graphical.test_forall fun w => (holds_meas (x.2 i).1 w).compl)
  exact (proper_meas b).inter (hm.inter hn)

lemma Realizes.local_change {μ : Measure AxisZ} {read : Reader} {r : Request} {k : Rule}
    (h : Realizes (localLaw μ read r.band) r k) : LocalChange μ read r k := by
  refine ⟨h.markov,h.measurable,fun x => ⟨h.law x,?_⟩,fuse _,fuse_meas _,
    fun _ _ hx hf => fuse_merged hx hf,h.result⟩
  have hm : Measurable (k.sample x) := h.measurable.comp measurable_prodMk_left
  rw [← h.law x]
  exact (ae_map_iff hm.aemeasurable (fresh_meas _ _)).mpr (Eventually.of_forall (h.fresh x))

lemma rule_of_ordered_pair {π : Measure (Code × Code)} [IsProbabilityMeasure π]
    {ν : Measure Code} {r : Request} (h₁ : π.map Prod.fst = ν)
    (h₂ : π.map Prod.snd = ProbabilityTheory.cond ν r.event)
    (ho : ∀ᵐ w ∂π, OrderedPair r.band w) : ∃ k, Realizes ν r k := by
  obtain ⟨s,hs,hπ⟩ := realize_pair h₁
  let g := fun w : Code × unitInterval => (w.1,s w.1 w.2)
  have hg : Measurable g := measurable_fst.prodMk hs
  let a := fun x u => extras r.band x (s x u)
  have ha : Measurable (uncurry a) := (extras_meas _).comp hg
  let k : Rule := ⟨uniformKernel ha,a⟩
  refine ⟨k,uniform_markov ha,ha,fun _ => rfl,fun x u => extras_fresh _ x (s x u),?_⟩
  have he : joined r.band k =ᵐ[ν.prod volume] Prod.snd ∘ g := by
    rw [← hπ] at ho
    filter_upwards [ae_of_ae_map hg.aemeasurable ho] with w hw
    exact fuse_extras hw
  rw [Measure.map_congr he,← Measure.map_map measurable_snd hg]
  exact (congrArg (fun ρ : Measure (Code × Code) => ρ.map Prod.snd) hπ).trans h₂

end TetrominoDeposition.Shells.Insertion
