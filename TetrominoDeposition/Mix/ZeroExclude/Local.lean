/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 3b: paths confined to a staircase of
sites. A site without clocks has no ring, so a path of the reduced clocks that ends a time step in
the set has not left it.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Blocks
public import TetrominoDeposition.Mix.ZeroTails.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails

/-! ### Clocks on a set of sites -/

/-- The clocks on S. The other sites have none. -/
def keepClocks (S : Set ℤ) (n : Counts) : Counts := fun i => if i ∈ S then n i else fun _ => 0

/-- The noise on S. -/
def keepNoise (S : Set ℤ) (w : Noise) : Noise := fun i => if i ∈ S then w i else fun _ => 0

variable {n : Counts} {w : Noise} {S : Set ℤ} {a s t : Time} {x y z : ℤ} {q : ℝ}

lemma in_window {e : Bool} {v : Time} (hv : v ∈ window e a t) : a < v ∧ v ≤ t := by
  cases e
  · exact ⟨hv.1,hv.2.le⟩
  · exact hv

lemma cadlag_zero {E : Type*} [TopologicalSpace E] (c : E) : IsCadlag fun _ : Time => c :=
  ⟨fun _ => continuousWithinAt_const,fun _ => ⟨c,tendsto_const_nhds⟩⟩

lemma left_const (c : ℕ) (u : Time) : leftLim (fun _ : Time => c) u = c := by
  by_cases h : 𝓝[<] u = ⊥
  · exact leftLim_eq_of_eq_bot _ h
  · have : (𝓝[<] u).NeBot := ⟨h⟩
    exact leftLim_eq_of_tendsto tendsto_const_nhds

lemma ring_keep (i : ℤ) (u : Time) : ring (keepClocks S n) i u ↔ i ∈ S ∧ ring n i u := by
  by_cases h : i ∈ S
  · simp [ring, keepClocks, h]
  · simp [ring, keepClocks, h, left_const]

lemma keep_regular (hn : regular n) : regular (keepClocks S n) := by
  intro i
  obtain ⟨h1,h2,h3,h4,h5⟩ := hn i
  refine ⟨?_,?_,?_,fun T => (h4 T).subset fun u hu => ⟨hu.1,((ring_keep i u).mp hu.2).2⟩,
    fun u hu => ?_⟩
  · by_cases h : i ∈ S <;> simp [keepClocks, h, h1]
  · by_cases h : i ∈ S
    · simpa [keepClocks, h] using h2
    · simpa [keepClocks, h] using monotone_const
  · by_cases h : i ∈ S
    · simpa [keepClocks, h] using h3
    · simpa only [keepClocks, h, ite_false] using cadlag_zero 0
  · obtain ⟨hi,hr⟩ := (ring_keep i u).mp hu
    obtain ⟨e,o⟩ := h5 u hr
    refine ⟨by simpa [keepClocks, hi] using e,fun j hj => ?_⟩
    by_cases h : j ∈ S
    · simpa [keepClocks, h] using o j hj
    · simp [keepClocks, h, left_const]

lemma chain_keep {k : ℕ} {A : Set Time} (h : chain (keepClocks S n) s k x A) :
    chain n s k x A := by
  induction k generalizing x A with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,h⟩ := h
    exact ⟨u,hu,j,hj,((ring_keep _ _).mp hr).2,c,hc,ih h⟩

lemma keep_good (hn : good n) : good (keepClocks S n) :=
  ⟨keep_regular hn.1,fun s t hst x => by
    obtain ⟨k,hk⟩ := hn.2 s t hst x
    exact ⟨k,fun h => hk (chain_keep h)⟩⟩

lemma keep_cadlag (hw : ∀ i, IsCadlag (w i)) (i : ℤ) : IsCadlag (keepNoise S w i) := by
  by_cases h : i ∈ S
  · simpa [keepNoise, h] using hw i
  · simpa only [keepNoise, h, ite_false] using cadlag_zero (0 : ℝ)

/-- A path of the clocks on S that ends in S is a path of all clocks. -/
lemma route_of_keep {e : Bool} {cs : List ℤ}
    (h : NoiseRoute 0 (keepClocks S n) (keepNoise S w) a e t x cs y q) (hy : y ∈ S) :
    NoiseRoute 0 n w a e t x cs y q := by
  induction h with
  | @stop e t x no =>
    have e₁ : keepNoise S w x = w x := by simp [keepNoise, hy]
    rw [e₁]
    exact .stop fun v hv hr => no v hv ((ring_keep x v).mpr ⟨hy,hr⟩)
  | @step e t x u c rest y q hu hit last hc tail ih =>
    obtain ⟨hx,hr⟩ := (ring_keep x u).mp hit
    have e₁ : keepNoise S w x = w x := by simp [keepNoise, hx]
    rw [e₁]
    exact .step hu hr (fun v hv hv' => last v hv ((ring_keep x v).mpr ⟨hx,hv'⟩)) hc (ih hy)

/-- A path that is in S at every cut is a path of the clocks on S. -/
lemma route_keep {e : Bool} {cs : List ℤ} (h : NoiseRoute 0 n w a e t x cs y q)
    (hat : before e a t)
    (inside : ∀ v, before e v t → a ≤ v → ∀ l₁ l₂ z q₁ q₂, NoiseRoute 0 n w v e t x l₁ z q₁ →
      NoiseRoute 0 n w a true v z l₂ y q₂ → cs = l₁ ++ l₂ → z ∈ S) :
    NoiseRoute 0 (keepClocks S n) (keepNoise S w) a e t x cs y q := by
  induction h with
  | @stop e t x no =>
    have hx : x ∈ S := inside a hat le_rfl [] [] x _ _ (.stop no)
      (.stop fun v hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)) rfl
    have e₁ : keepNoise S w x = w x := by simp [keepNoise, hx]
    rw [← e₁]
    exact .stop fun v hv hr => no v hv ((ring_keep x v).mp hr).2
  | @step e t x u c rest y q hu hit last hc tail ih =>
    have hau : a < u := (in_window hu).1
    have hut : before e u t := by
      cases e
      · exact hu.2
      · exact hu.2
    have hx : x ∈ S := by
      refine inside u hut hau.le [] (c :: rest) x _ _ (.stop fun v hv hr => ?_)
        (.step (show u ∈ window true a u from ⟨hau,le_rfl⟩) hit (fun v hv _ => hv.2) hc tail) rfl
      have hv' := in_window hv
      have : v ∈ window e a t := by
        cases e
        · exact ⟨hau.trans hv.1,hv.2⟩
        · exact ⟨hau.trans hv.1,hv.2⟩
      exact absurd (last v this hr) (not_le.mpr hv'.1)
    have e₁ : keepNoise S w x = w x := by simp [keepNoise, hx]
    rw [← e₁]
    refine .step hu ((ring_keep x u).mpr ⟨hx,hit⟩)
      (fun v hv hr => last v hv ((ring_keep x v).mp hr).2) hc
      (ih hau fun v hv hav l₁ l₂ z q₁ q₂ h₁ h₂ el => ?_)
    have huv : u ∈ window e v t := by
      cases e
      · exact ⟨hv,hu.2⟩
      · exact ⟨hv,hu.2⟩
    have hvt : before e v t := by
      cases e
      · exact lt_trans hv hut
      · exact (le_of_lt hv).trans hut
    refine inside v hvt hav (c :: l₁) l₂ z _ q₂
      (.step huv hit (fun r hr hr' => last r ?_ hr') hc h₁) h₂ (by rw [el]; rfl)
    cases e
    · exact ⟨hav.trans_lt hr.1,hr.2⟩
    · exact ⟨hav.trans_lt hr.1,hr.2⟩

/-! ### Confined paths as events -/

section Event

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {τ : ℕ → Time} {B : ℕ → Set ℤ}

/-- One time step on the clocks of S. -/
def step (S : Set ℤ) (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (y x : ℤ) (c : ℝ) : Set Ω :=
  reach (fun ω => keepClocks S (N ω)) (fun ω => keepNoise S (W ω)) a t y x c

lemma step_iff {ω : Ω} (hω : Fine (N ω) (W ω)) (hat : a ≤ t) {c : ℝ} :
    ω ∈ step S N W a t y x c ↔
      ∃ q, c < q ∧ Hop (keepClocks S (N ω)) (keepNoise S (W ω)) a t y x q :=
  reach_iff (N := fun ω => keepClocks S (N ω)) (W := fun ω => keepNoise S (W ω))
    (keep_good hω.1) (keep_cadlag hω.2) hat

/-- Confined paths from the output y at age τ j down to x at the cut τ 0 with noise above c: at
the time step i the path is in B i. -/
def confined (B : ℕ → Set ℤ) (τ : ℕ → Time) (N : Ω → Counts) (W : Ω → Noise) :
    ℕ → ℤ → ℤ → ℝ → Set Ω
  | 0, y, x, c => {_ω | y = x ∧ c < 0}
  | j+1, y, x, c => ⋃ z : ℤ, ⋃ _ : z ∈ B j, ⋃ r : ℚ,
      step (B j) N W (τ j) (τ (j+1)) y z r ∩ confined B τ N W j z x (c - r)

/-- The cells of the staircase. -/
def stairs (B : ℕ → Set ℤ) : Set ((ℤ × Bool) × ℕ) := {k | k.1.1 ∈ B k.2}

/-- What is read from a set of cells. -/
@[instance_reducible] def Read (N : Ω → Counts) (W : Ω → Noise) (τ : ℕ → Time)
    (K : Set ((ℤ × Bool) × ℕ)) :
    MeasurableSpace Ω :=
  ⨆ k ∈ K, MeasurableSpace.comap (cell N W (τ k.2) (τ (k.2+1)) k.1) inferInstance

lemma step_read (j : ℕ) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Read N W τ (stairs B)] (step (B j) N W (τ j) (τ (j+1)) y x c) := by
  let _ : MeasurableSpace Ω := Read N W τ (stairs B)
  rw [step, reach_slab]
  refine Measurable.of_eval (α := Ω) (fun p => ?_) (reachSet_meas _ _ _ _)
  by_cases hp : p.1 ∈ B j
  · have e : (fun ω => slab (fun ω => keepClocks (B j) (N ω)) (fun ω => keepNoise (B j) (W ω))
        (τ j) (τ (j+1)) ω p) = cell N W (τ j) (τ (j+1)) p := by
      funext ω u
      rcases p with ⟨i,b⟩
      have hp' : i ∈ B j := hp
      cases b <;> simp [slab, cell, joint, keepClocks, keepNoise, hp']
    rw [e]
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup₂_of_le (f := fun k (_ : k ∈ stairs B) =>
      MeasurableSpace.comap (cell N W (τ k.2) (τ (k.2+1)) k.1) inferInstance) (p,j) hp le_rfl
  · have e : (fun ω => slab (fun ω => keepClocks (B j) (N ω)) (fun ω => keepNoise (B j) (W ω))
        (τ j) (τ (j+1)) ω p) = fun _ _ => 0 := by
      funext ω u
      rcases p with ⟨i,b⟩
      have hp' : i ∉ B j := hp
      cases b <;> simp [slab, cell, joint, keepClocks, keepNoise, hp']
    rw [e]
    exact measurable_const

lemma confined_read (j : ℕ) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Read N W τ (stairs B)] (confined B τ N W j y x c) := by
  induction j generalizing y c with
  | zero => exact MeasurableSet.const _
  | succ j ih =>
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun r =>
      (step_read j y z r).inter (ih z _)

/-- A confined path is a path. -/
lemma hop_of_confined (hτ : Monotone τ) {ω : Ω} (hω : Fine (N ω) (W ω)) {j : ℕ} {c : ℝ}
    (h : ω ∈ confined B τ N W j y x c) :
    ∃ q, c < q ∧ Hop (N ω) (W ω) (τ 0) (τ j) y x q := by
  induction j generalizing y c with
  | zero =>
    obtain ⟨rfl,hc⟩ := h
    obtain ⟨q,hq⟩ := hop_stay hω.1.1 (W ω) (τ 0) (τ 0) y
    obtain ⟨-,rfl⟩ := hop_self hq
    exact ⟨0,hc,hq⟩
  | succ j ih =>
    simp only [confined, mem_iUnion] at h
    obtain ⟨z,hz,r,h₁,h₂⟩ := h
    obtain ⟨q₂,hq₂,p₂⟩ := ih h₂
    obtain ⟨q₁,hq₁,l,p₁⟩ := (step_iff hω (hτ (Nat.le_succ j))).mp h₁
    exact ⟨q₁ + q₂,by linarith,Hop.join ⟨l,route_of_keep p₁ hz⟩ p₂ (hτ (Nat.zero_le j))
      (hτ (Nat.le_succ j))⟩

/-- A path that stays in the staircase is confined. -/
lemma confined_of_route (hτ : Monotone τ) {ω : Ω} (hω : Fine (N ω) (W ω)) {j : ℕ} {c : ℝ}
    {cs : List ℤ} (h : NoiseRoute 0 (N ω) (W ω) (τ 0) true (τ j) y cs x q) (hc : c < q)
    (inside : ∀ i < j, ∀ v, τ i ≤ v → v ≤ τ (i+1) → ∀ l₁ l₂ z q₁ q₂,
      NoiseRoute 0 (N ω) (W ω) v true (τ j) y l₁ z q₁ →
      NoiseRoute 0 (N ω) (W ω) (τ 0) true v z l₂ x q₂ → cs = l₁ ++ l₂ → z ∈ B i) :
    ω ∈ confined B τ N W j y x c := by
  induction j generalizing y c cs q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hop_self ⟨cs,h⟩
    exact ⟨rfl,hc⟩
  | succ j ih =>
    have h0j : τ 0 ≤ τ j := hτ (Nat.zero_le j)
    have hjj : τ j ≤ τ (j+1) := hτ (Nat.le_succ j)
    obtain ⟨l,m,z,q₁,q₂,h₁,h₂,el,rfl⟩ := route_split h0j h (.inl ⟨rfl,hjj⟩)
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show c - q₂ < q₁ by linarith)
    simp only [confined, mem_iUnion]
    refine ⟨z,inside j (Nat.lt_succ_self j) (τ j) le_rfl hjj l m z q₁ q₂ h₁ h₂ el,r,?_,
      ih h₂ (by linarith) fun i hi v hv hv' l₁ l₂ z' p₁ p₂ g₁ g₂ em => ?_⟩
    · refine (step_iff hω hjj).mpr ⟨q₁,hr₂,l,?_⟩
      refine route_keep h₁ hjj fun v hv hav l₁ l₂ z' p₁ p₂ g₁ g₂ em => ?_
      refine inside j (Nat.lt_succ_self j) v hav hv l₁ (l₂ ++ m) z' p₁ (p₂ + q₂) g₁
        (g₂.join (show before true (τ j) v from hav) h0j h₂) ?_
      rw [el, em, List.append_assoc]
    · have hvj : v ≤ τ j := hv'.trans (hτ hi)
      exact inside i (hi.trans (Nat.lt_succ_self j)) v hv hv' (l ++ l₁) l₂ z' (q₁ + p₁) p₂
        (h₁.join (show before true (τ j) (τ (j+1)) from hjj) hvj g₁) g₂
        (by rw [el, em, List.append_assoc])

end Event

end TetrominoDeposition.Mix.ZeroExclude
