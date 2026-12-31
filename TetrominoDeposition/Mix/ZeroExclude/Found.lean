/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 6a: the event that some path joins two
given sets with enough noise. It is read from one time step, and shifts keep its probability. Also
the cut of one path at all multiples of T.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Tube

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails

section Event

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {a t : Time} {R : Set (ℤ × ℤ)}
  {lev : ℤ → ℤ → ℝ}

/-- Some path from an output y to a site x, with (y,x) in R, has noise above lev y x. -/
def found (R : Set (ℤ × ℤ)) (lev : ℤ → ℤ → ℝ) (N : Ω → Counts) (W : Ω → Noise) (a t : Time) :
    Set Ω := ⋃ e : ℤ × ℤ, ⋃ _ : e ∈ R, reach N W a t e.1 e.2 (lev e.1 e.2)

lemma mem_found {ω : Ω} (hω : Fine (N ω) (W ω)) (hat : a ≤ t) :
    ω ∈ found R lev N W a t ↔
      ∃ (y x : ℤ) (q : ℝ), (y,x) ∈ R ∧ lev y x < q ∧ Hop (N ω) (W ω) a t y x q := by
  simp only [found, mem_iUnion, reach_iff hω.1 hω.2 hat]
  constructor
  · rintro ⟨⟨y,x⟩,hR,q,hq,hop⟩; exact ⟨y,x,q,hR,hq,hop⟩
  · rintro ⟨y,x,q,hR,hq,hop⟩; exact ⟨(y,x),hR,q,hq,hop⟩

lemma found_slab : MeasurableSet[MeasurableSpace.comap (slab N W a t) inferInstance]
    (found R lev N W a t) := by
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ => ?_
  rw [reach_slab]
  exact ⟨_,reachSet_meas _ _ _ _,rfl⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma slab_meas (h : StickyNoise P N W) (a t : Time) : Measurable (slab N W a t) :=
  Measurable.of_eval fun p => cell_meas h a t p

omit [IsProbabilityMeasure P] in
lemma found_meas (h : StickyNoise P N W) : MeasurableSet (found R lev N W a t) :=
  (slab_meas h a t).comap_le _ found_slab

/-- **Shifts keep the probability.** -/
theorem found_prob (h : BrownianClocks P N W) (a T : Time) (p : ℤ) :
    P (found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) N W a (a + T)) =
      P (found R lev N W 0 T) := by
  have hm := move_clocks h a p
  have key : P (found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) N W a (a+T)) =
      P (found R lev (fun ω => moveClocks a p (N ω)) (fun ω => moveNoise a p (W ω)) 0 T) := by
    refine measure_congr ?_
    filter_upwards [paths_good h,paths_good hm] with ω hω hω'
    rw [mem_found hω le_self_add, mem_found (N := fun ω => moveClocks a p (N ω))
      (W := fun ω => moveNoise a p (W ω)) hω' (zero_le : (0 : Time) ≤ T)]
    constructor
    · rintro ⟨y,x,q,hR,hq,hop⟩
      refine ⟨y - p,x - p,q,hR,hq,?_⟩
      rw [hop_move hω.1.1 hω.2, sub_add_cancel, sub_add_cancel, add_zero]
      exact hop
    · rintro ⟨y,x,q,hR,hq,hop⟩
      rw [hop_move hω.1.1 hω.2, add_zero] at hop
      exact ⟨y + p,x + p,q,by simpa using hR,by simpa using hq,hop⟩
  have canon : MeasurableSet
      (found R lev (Prod.fst : Counts × Noise → Counts) Prod.snd 0 T) :=
    (Measurable.of_eval fun p => cell_canon 0 T p : Measurable
      (slab (Prod.fst : Counts × Noise → Counts) Prod.snd 0 T)).comap_le _ found_slab
  have law (M : Ω → Counts) (V : Ω → Noise) (g : BrownianClocks P M V) :
      P (found R lev M V 0 T) = P.map (fun ω => (M ω,V ω))
        (found R lev (Prod.fst : Counts × Noise → Counts) Prod.snd 0 T) := by
    rw [Measure.map_apply (g.1.1.prodMk g.2.1) canon]
    refine congrArg P ?_
    simp only [found, reach, preimage_iUnion, preimage_iInter]
    rfl
  rw [key, law _ _ hm, law _ _ h, (env_law hm h).map_eq]

end Event

section Chain

variable {n : Counts} {w : Noise} {σ : ℕ → Time}

/-- One path cut at the ages σ 0, …, σ j. The pieces are counted from the output. -/
lemma chain_cuts (hσ : Monotone σ) (j : ℕ) {S : ℕ → ℤ → Prop} {y x : ℤ} {cs : List ℤ} {q : ℝ}
    (h : NoiseRoute 0 n w (σ 0) true (σ j) y cs x q)
    (site : ∀ i ≤ j, ∀ (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ),
      NoiseRoute 0 n w (σ i) true (σ j) y l₁ z q₁ →
      NoiseRoute 0 n w (σ 0) true (σ i) z l₂ x q₂ → cs = l₁ ++ l₂ → S i z) :
    ∃ (p : ℕ → ℤ) (r : Fin j → ℝ), p 0 = y ∧ p j = x ∧ (∀ i ≤ j, S (j - i) (p i)) ∧
      (∀ i : Fin j, Hop n w (σ (j - 1 - i)) (σ (j - 1 - i + 1)) (p i) (p (i + 1)) (r i)) ∧
      ∑ i, r i = q := by
  induction j generalizing y cs q with
  | zero =>
    obtain ⟨q₀,g₀⟩ := (⟨_,.stop fun _ hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)⟩ :
      ∃ q, NoiseRoute 0 n w (σ 0) true (σ 0) y [] y q)
    have hy : S 0 y := site 0 le_rfl [] cs y _ _ g₀ h rfl
    obtain ⟨rfl,rfl⟩ := hop_self ⟨cs,h⟩
    refine ⟨fun _ => x,Fin.elim0,rfl,rfl,fun i hi => ?_,fun i => i.elim0,by simp⟩
    obtain rfl := Nat.le_zero.mp hi
    exact hy
  | succ j ih =>
    have h0 : σ 0 ≤ σ j := hσ (Nat.zero_le j)
    have h1 : σ j ≤ σ (j+1) := hσ (Nat.le_succ j)
    obtain ⟨q₀,g₀⟩ := (⟨_,.stop fun _ hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)⟩ :
      ∃ q, NoiseRoute 0 n w (σ (j+1)) true (σ (j+1)) y [] y q)
    have hy : S (j+1) y := site (j+1) le_rfl [] cs y _ _ g₀ h rfl
    obtain ⟨l,m,z,q₁,q₂,g₁,g₂,el,rfl⟩ := route_split h0 h (.inl ⟨rfl,h1⟩)
    obtain ⟨p,r,hp,hpj,hS,hr,sum⟩ := ih g₂ fun i hi l₁ l₂ z' p₁ p₂ f₁ f₂ em =>
      site i (hi.trans (Nat.le_succ j)) (l ++ l₁) l₂ z' (q₁ + p₁) p₂
        (g₁.join (show before true (σ j) (σ (j+1)) from h1) (hσ hi) f₁) f₂
        (by rw [el, em, List.append_assoc])
    let p' : ℕ → ℤ := fun i => Nat.casesOn i y p
    refine ⟨p',Fin.cons q₁ r,rfl,hpj,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hy
      | succ i =>
        have e : j + 1 - (i + 1) = j - i := by omega
        rw [e]
        exact hS i (by omega)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · have : Hop n w (σ j) (σ (j+1)) y (p 0) q₁ := ⟨l,by rw [hp]; exact g₁⟩
        simpa [p'] using this
      · have e : j + 1 - 1 - (i.succ : ℕ) = j - 1 - i := by rw [Fin.val_succ]; omega
        rw [e, Fin.cons_succ, Fin.val_succ]
        exact hr i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [sum]

end Chain

end TetrominoDeposition.Mix.ZeroExclude
