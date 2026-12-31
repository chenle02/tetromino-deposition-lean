/-
Le Chen. A part of the proof. The changes of one clock in the four strips, one after
another, and their joint density. Lines are read from the clocks of their strip only. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchChangesTarget
public import TetrominoDeposition.Exchange.MatchCompare
import TetrominoDeposition.Shells.Variables.PathMatch
import TetrominoDeposition.Cell.CombineLaws

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Shells.Lines
open Cell (AxisZ Tag)
open Diameter (Region)

/-- A crossing of a strip reads the launches of the strip only. -/
theorem follows_same {S : Scales} {v a r d e s : ℝ} {l : Datum} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (H : Follows S v a r d e s l X) :
    Follows S v a r d e s l Y := by
  obtain ⟨p,hp,hr⟩ := H
  exact ⟨p,persist hp fun t h1 h2 e => h t ⟨time_mono h1,time_mono h2⟩ _,hr⟩

/-- So does the bound for the segments in a strip. -/
theorem single_same {S : Scales} {v a r d e s H : ℝ} {k : ℕ} {l : Fin k → Datum}
    {N N' : Set (ℝ × Tag)} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (hN : N' ⊆ N)
    (K : Single S v a r d e s H l N X) : Single S v a r d e s H l N' Y := by
  intro p hp h1 h2 ⟨q,hq,hu⟩ hc
  refine K p (persist (a := p.first) (b := p.last) ⟨hp,rfl,rfl⟩ fun t k1 k2 e => ?_).1 h1 h2
    ⟨q,hN hq,hu⟩ hc
  exact (h t ⟨time_mono (h1.trans k1),time_mono (k2.trans h2)⟩ _).symm

/-- The points that are added: all of N, or none if one has the time of a launch. -/
def gate (X : AxisZ) (N : Set (ℝ × Tag)) : Set (ℝ × Tag) :=
  {q | q ∈ N ∧ ∀ p ∈ N, ∀ z, ¬ Launch X p.1 z}

/-- A change after other additions outside its closed strip acts as on the clock itself. -/
lemma change_step {Q : Region} {V : Type} [MeasurableSpace V] {pts : Clock → V → Set (ℝ × Tag)}
    {c : Clock → V → Clock} (H : Change Q pts c) {X Y : Clock} {M : Set (ℝ × Tag)}
    (hY : ∀ t z, Launch Y.1 t z ↔ Launch X.1 t z ∨ (t,z) ∈ M)
    (hM : ∀ q ∈ M, q.1 ∉ Icc Q.lo Q.hi) (x : V) (t : ℝ) (z : Tag) :
    Launch (c Y x).1 t z ↔ Launch X.1 t z ∨ (t,z) ∈ M ∪ gate X.1 (pts X x) := by
  have e : pts Y x = pts X x := H.reads Y X (fun t ht z _ => by
    rw [hY]; exact or_iff_left fun hq => hM _ hq ht) x
  have hf : (∀ p ∈ pts Y x, ∀ z, ¬ Launch Y.1 p.1 z) ↔
      ∀ p ∈ pts X x, ∀ z, ¬ Launch X.1 p.1 z := by
    rw [e]
    refine forall₂_congr fun p hp => forall_congr' fun z => not_congr ?_
    rw [hY]
    exact or_iff_left fun hq => hM _ hq (Ioo_subset_Icc_self ((H.inside X x).2 p hp).1)
  by_cases h : ∀ p ∈ pts X x, ∀ z, ¬ Launch X.1 p.1 z
  · rw [(H.adds Y x (hf.2 h)).2,hY,e,or_assoc]
    refine or_congr_right (or_congr_right ⟨fun hq => ⟨hq,h⟩,fun hq => hq.1⟩)
  · have hs : c Y x = Y := H.stays Y x (by
      have := mt hf.1 h
      push Not at this
      exact this)
    rw [hs,hY]
    exact or_congr_right ⟨.inl,fun g => g.resolve_right fun hq => h hq.2⟩

section Four

variable {V : Fin 4 → Type} [∀ i, MeasurableSpace (V i)]

/-- The randomness of the four strips of one clock. -/
abbrev Quad (V : Fin 4 → Type) : Type := V 0 × V 1 × V 2 × V 3

def pick : ∀ i : Fin 4, Quad V → V i
  | 0 => fun x => x.1
  | 1 => fun x => x.2.1
  | 2 => fun x => x.2.2.1
  | 3 => fun x => x.2.2.2

/-- The four changes in order. -/
def run (c : ∀ i, Clock → V i → Clock) (X : Clock) (x : Quad V) : Clock :=
  c 3 (c 2 (c 1 (c 0 X x.1) x.2.1) x.2.2.1) x.2.2.2

/-- The points added in all strips. -/
def runs (pts : ∀ i, Clock → V i → Set (ℝ × Tag)) (X : Clock) (x : Quad V) : Set (ℝ × Tag) :=
  {q | ∃ i, q ∈ gate X.1 (pts i X (pick i x))}

variable {Q : Fin 4 → Region} {pts : ∀ i, Clock → V i → Set (ℝ × Tag)}
  {c : ∀ i, Clock → V i → Clock}

/-- The launches after the four changes. Different strips share faces at most. -/
theorem run_launch (H : ∀ i, Change (Q i) (pts i) (c i))
    (hd : ∀ i j, i ≠ j → ∀ t ∈ Ioo (Q i).lo (Q i).hi, t ∉ Icc (Q j).lo (Q j).hi) (X : Clock)
    (x : Quad V) (t : ℝ) (z : Tag) :
    Launch (run c X x).1 t z ↔ Launch X.1 t z ∨ (t,z) ∈ runs pts X x := by
  have hq (i j : Fin 4) (hij : i ≠ j) : ∀ q ∈ gate X.1 (pts i X (pick i x)),
      q.1 ∉ Icc (Q j).lo (Q j).hi := fun q hq =>
    hd i j hij _ (((H i).inside X _).2 q hq.1).1
  have h0 := change_step (H 0) (X := X) (Y := X) (M := ∅) (fun t z => by simp) (by simp) x.1
  have h1 := change_step (H 1) h0 (by
    rintro q (hq'|hq')
    · exact hq'.elim
    · exact hq 0 1 (by decide) q hq') x.2.1
  have h2 := change_step (H 2) h1 (by
    rintro q ((hq'|hq')|hq')
    · exact hq'.elim
    · exact hq 0 2 (by decide) q hq'
    · exact hq 1 2 (by decide) q hq') x.2.2.1
  have h3 := change_step (H 3) h2 (by
    rintro q (((hq'|hq')|hq')|hq')
    · exact hq'.elim
    · exact hq 0 3 (by decide) q hq'
    · exact hq 1 3 (by decide) q hq'
    · exact hq 2 3 (by decide) q hq') x.2.2.2
  refine (h3 t z).trans (or_congr_right ?_)
  simp only [runs,mem_union,mem_empty_iff_false,false_or,mem_ofPred_eq]
  constructor
  · rintro (((h|h)|h)|h)
    exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨3,h⟩]
  · rintro ⟨i,h⟩
    fin_cases i
    exacts [.inl (.inl (.inl h)),.inl (.inl (.inr h)),.inl (.inr h),.inr h]

lemma run_meas (h : ∀ i, Measurable (uncurry (c i))) : Measurable (uncurry (run c)) :=
  (h 3).comp (((h 2).comp (((h 1).comp (((h 0).comp (measurable_fst.prodMk
    measurable_snd.fst)).prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd.fst)).prodMk measurable_snd.snd.snd.snd)

variable {ρ : ∀ i, Measure (V i)} [∀ i, IsProbabilityMeasure (ρ i)]

/-- The law of the randomness of one clock. -/
def quad (ρ : ∀ i, Measure (V i)) : Measure (Quad V) :=
  (ρ 0).prod ((ρ 1).prod ((ρ 2).prod (ρ 3)))

instance : IsProbabilityMeasure (quad ρ) := by unfold quad; infer_instance

lemma pick_law (i : Fin 4) : MeasurePreserving (pick i) (quad ρ) (ρ i) := by
  unfold quad
  fin_cases i
  · exact measurePreserving_fst
  · exact measurePreserving_fst.comp measurePreserving_snd
  · exact (measurePreserving_fst.comp measurePreserving_snd).comp measurePreserving_snd
  · exact (measurePreserving_snd.comp measurePreserving_snd).comp measurePreserving_snd

/-- Independent successes in the four strips. -/
lemma quad_success {H : ∀ i, Set (V i)} {q : Fin 4 → ℝ≥0∞} (h : ∀ i, q i ≤ ρ i (H i)) :
    ∏ i, q i ≤ quad ρ {x | ∀ i, pick i x ∈ H i} := by
  have e : {x : Quad V | ∀ i, pick i x ∈ H i} = H 0 ×ˢ (H 1 ×ˢ (H 2 ×ˢ H 3)) := by
    ext x
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨h0,h1,h2,h3⟩ i
      fin_cases i
      exacts [h0,h1,h2,h3]
  rw [e,quad,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Fin.prod_univ_four,mul_assoc,
    mul_assoc]
  exact mul_le_mul' (h 0) (mul_le_mul' (h 1) (mul_le_mul' (h 2) (h 3)))

end Four

section Density

variable {X V V' : Type*} [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace V']
  {θ : Measure X} [IsProbabilityMeasure θ] {ρ : Measure V} [IsProbabilityMeasure ρ]
  {ρ' : Measure V'} [IsProbabilityMeasure ρ'] {K K' : ℝ≥0∞}

/-- Densities of two changes one after the other multiply. -/
lemma comp_density {c : X → V → X} {c' : X → V' → X} (hc : Measurable (uncurry c))
    (hc' : Measurable (uncurry c')) (h : (θ.prod ρ).map (uncurry c) ≤ K • θ)
    (h' : (θ.prod ρ').map (uncurry c') ≤ K' • θ) :
    (θ.prod (ρ.prod ρ')).map (uncurry fun x (w : V × V') => c' (c x w.1) w.2) ≤
      (K*K') • θ := by
  have ha := (measurePreserving_prodAssoc θ ρ ρ').symm
  have hp : Measurable (Prod.map (uncurry c) (id : V' → V')) := hc.prodMap measurable_id
  have e : (θ.prod (ρ.prod ρ')).map (uncurry fun x (w : V × V') => c' (c x w.1) w.2) =
      (((θ.prod ρ).map (uncurry c)).prod ρ').map (uncurry c') := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := θ.prod ρ) hc.aemeasurable).2 inferInstance
    have e1 : ((θ.prod ρ).map (uncurry c)).prod ρ' =
        ((θ.prod ρ).prod ρ').map (Prod.map (uncurry c) id) := by
      rw [← Measure.map_prod_map _ _ hc measurable_id,Measure.map_id]
    rw [e1,Measure.map_map hc' hp,← ha.map_eq,Measure.map_map (hc'.comp hp) ha.measurable]
    rfl
  rw [e]
  calc _ ≤ ((K • θ).prod ρ').map (uncurry c') := Measure.map_mono (Measure.prod_mono h le_rfl) hc'
    _ = K • (θ.prod ρ').map (uncurry c') := by
        rw [Measure.prod_smul_left,Measure.map_smul]
        exact hc'.aemeasurable
    _ ≤ K • (K' • θ) := by gcongr
    _ = _ := (mul_smul _ _ _).symm

/-- The same change on two independent copies with independent randomness. -/
lemma pair_density {c : X → V → X} (hc : Measurable (uncurry c))
    (h : (θ.prod ρ).map (uncurry c) ≤ K • θ) (hK : K ≠ ⊤) :
    ((θ.prod θ).prod (ρ.prod ρ)).map
      (uncurry fun (x : X × X) (w : V × V) => (c x.1 w.1,c x.2 w.2)) ≤ (K*K) • θ.prod θ := by
  have hs := Cell.pair_by_side θ θ ρ ρ
  have := (Measure.isProbabilityMeasure_map_iff (μ := θ.prod ρ) hc.aemeasurable).2 inferInstance
  have e : ((θ.prod θ).prod (ρ.prod ρ)).map
      (uncurry fun (x : X × X) (w : V × V) => (c x.1 w.1,c x.2 w.2)) =
      ((θ.prod ρ).map (uncurry c)).prod ((θ.prod ρ).map (uncurry c)) := by
    rw [Measure.map_prod_map _ _ hc hc,← hs.map_eq,
      Measure.map_map (hc.prodMap hc) hs.measurable]
    rfl
  have hf : IsFiniteMeasure (K • θ) := Measure.smul_finite θ hK
  rw [e]
  calc _ ≤ (K • θ).prod (K • θ) := Measure.prod_mono h h
    _ = _ := by rw [Measure.prod_smul_left,Measure.prod_smul_right,mul_smul]

end Density

/-- The density of the four changes of one clock. -/
theorem run_density {V : Fin 4 → Type} [∀ i, MeasurableSpace (V i)] {ρ : ∀ i, Measure (V i)}
    [∀ i, IsProbabilityMeasure (ρ i)] {c : ∀ i, Clock → V i → Clock} {θ : Measure Clock}
    [IsProbabilityMeasure θ] (hc : ∀ i, Measurable (uncurry (c i))) {K : Fin 4 → ℝ≥0∞}
    (h : ∀ i, (θ.prod (ρ i)).map (uncurry (c i)) ≤ K i • θ) :
    (θ.prod (quad ρ)).map (uncurry (run c)) ≤ (∏ i, K i) • θ := by
  have m23 : Measurable (uncurry fun X (w : V 2 × V 3) => c 3 (c 2 X w.1) w.2) :=
    (hc 3).comp (((hc 2).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)
  have h23 := comp_density (hc 2) (hc 3) (h 2) (h 3)
  have m13 : Measurable (uncurry fun X (w : V 1 × V 2 × V 3) =>
      c 3 (c 2 (c 1 X w.1) w.2.1) w.2.2) :=
    m23.comp (((hc 1).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)
  have h13 := comp_density (hc 1) m23 (h 1) h23
  have h03 := comp_density (hc 0) m13 (h 0) h13
  rw [Fin.prod_univ_four,mul_assoc,mul_assoc]
  exact h03

end TetrominoDeposition.Exchange.Match
