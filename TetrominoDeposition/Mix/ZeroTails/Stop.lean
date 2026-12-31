/-
Le Chen. Proof of `ZeroTails`, step 7: the first grid cut at which some path from a box
of outputs has a high reward. After it the best path of the remaining past is not low with
probability 1/2, so the box bound applies to the whole window.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Box

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical ZeroRays ZeroScore

/-- The centred reward at the slope b of a path from y to x over (a,t] with noise q. -/
def rew (g : ℝ → ℝ) (b : ℝ) (a t : Time) (y x : ℤ) (q : ℝ) : ℝ :=
  q + b * ((x : ℝ) - y) - ((t : ℝ) - a) * g b

/-- The displacement about the line of slope ν. -/
def dis (ν : ℝ) (a t : Time) (y x : ℤ) : ℝ := (x : ℝ) - y - ν * ((t : ℝ) - a)

lemma rew_add (g : ℝ → ℝ) (b : ℝ) (a s t : Time) (y z x : ℤ) (q q' : ℝ) :
    rew g b a t y x (q + q') = rew g b s t y z q + rew g b a s z x q' := by
  simp only [rew]; ring

lemma dis_add (ν : ℝ) (a s t : Time) (y z x : ℤ) :
    dis ν a t y x = dis ν s t y z + dis ν a s z x := by
  simp only [dis]; ring

/-- The noise for which the reward is c. -/
def level (g : ℝ → ℝ) (b : ℝ) (a t : Time) (y x : ℤ) (c : ℝ) : ℝ :=
  c - b * ((x : ℝ) - y) + ((t : ℝ) - a) * g b

lemma level_lt {g : ℝ → ℝ} {b : ℝ} {a t : Time} {y x : ℤ} {c q : ℝ} :
    level g b a t y x c < q ↔ c < rew g b a t y x q := by
  simp only [level, rew]; constructor <;> intro h <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν θ η B : ℝ}

/-- The regular event of all path statements. -/
def Fine (n : Counts) (w : Noise) : Prop := good n ∧ ∀ i, IsCadlag (w i)

lemma Facts.fine (F : Facts g P N W b ν η B) : ∀ᵐ ω ∂P, Fine (N ω) (W ω) := paths_good F.clocks

omit [IsProbabilityMeasure P] in
lemma Facts.sticky (F : Facts g P N W b ν η B) : StickyNoise P N W := (mix F.clocks).toStickyNoise

omit [MeasurableSpace Ω] in
lemma mem_reach {ω : Ω} (hω : Fine (N ω) (W ω)) {a t : Time} (hat : a ≤ t) {y x : ℤ} {c : ℝ} :
    ω ∈ reach N W a t y x (level g b a t y x c) ↔
      ∃ q, c < rew g b a t y x q ∧ Hop (N ω) (W ω) a t y x q := by
  rw [reach_iff hω.1 hω.2 hat]
  simp only [level_lt]

/-- One path bounds the score from below. -/
lemma centred_ge {n : Counts} {w : Noise} (hn : good n) {t : Time} {y x : ℤ} {q : ℝ}
    (h : Hop n w 0 t y x q) :
    rew g b 0 t y x q + θ * dis ν 0 t y x ≤ centred g b ν θ n w y t := by
  obtain ⟨p,hp,e₁,e₂⟩ := hop_mem.mp h
  have := (straight_greatest hn w (b + θ) y 0 t).2 (mem_image_of_mem _ hp)
  rw [e₁, e₂] at this
  simp only [rew, dis, centred, NNReal.coe_zero]
  linarith

/-- The best path. -/
lemma centred_path {n : Counts} (hn : good n) (w : Noise) (t : Time) (y : ℤ) : ∃ x q,
    Hop n w 0 t y x q ∧ centred g b ν θ n w y t = rew g b 0 t y x q + θ * dis ν 0 t y x := by
  obtain ⟨p,hp,e⟩ := (straight_greatest hn w (b + θ) y 0 t).1
  refine ⟨p.2.1,p.2.2,hop_mem.mpr ⟨p,hp,rfl,rfl⟩,?_⟩
  dsimp only at e
  simp only [rew, dis, centred, ← e, NNReal.coe_zero]
  ring

/-- Low score of the past, as an event of the past. -/
def low (g : ℝ → ℝ) (b ν θ : ℝ) (N : Ω → Counts) (W : Ω → Noise) (t : Time) (y : ℤ) (c : ℝ) :
    Set Ω :=
  (⋃ x, reach N W 0 t y x (level g b 0 t y x (c - θ * dis ν 0 t y x)))ᶜ

omit [MeasurableSpace Ω] in
lemma low_past (t : Time) (y : ℤ) (c : ℝ) : MeasurableSet[Past N W t] (low g b ν θ N W t y c) :=
  (MeasurableSet.iUnion fun x => reach_past bot_le le_rfl y x _).compl

omit [MeasurableSpace Ω] in
lemma mem_low {ω : Ω} (hω : Fine (N ω) (W ω)) {t : Time} {y : ℤ} {c : ℝ} :
    ω ∈ low g b ν θ N W t y c ↔ centred g b ν θ (N ω) (W ω) y t ≤ c := by
  simp only [low, mem_compl_iff, mem_iUnion, mem_reach hω (show (0 : Time) ≤ t from bot_le)]
  constructor
  · intro h
    obtain ⟨x,q,hx,e⟩ := centred_path (g := g) (b := b) (ν := ν) (θ := θ) hω.1 (W ω) t y
    by_contra hc
    exact h ⟨x,q,by rw [e] at hc; linarith,hx⟩
  · rintro h ⟨x,q,hq,hx⟩
    have := centred_ge (g := g) (b := b) (ν := ν) (θ := θ) hω.1 hx
    linarith

/-- Some path from the box [m,m+L] down to the cut a has reward plus η|d| above c. -/
def high (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (W : Ω → Noise) (L m c : ℝ) (a t : Time) :
    Set Ω :=
  ⋃ y : ℤ, ⋃ _ : m ≤ y ∧ (y : ℝ) ≤ m + L, ⋃ x : ℤ,
    reach N W a t y x (level g b a t y x (c - η * |dis ν a t y x|))

omit [MeasurableSpace Ω] in
lemma high_future (L m c : ℝ) (a t : Time) :
    MeasurableSet[Future N W a] (high g b ν η N W L m c a t) :=
  MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun x =>
    reach_future a t y x _

omit [MeasurableSpace Ω] in
lemma mem_high {ω : Ω} (hω : Fine (N ω) (W ω)) {L m c : ℝ} {a t : Time} (hat : a ≤ t) :
    ω ∈ high g b ν η N W L m c a t ↔ ∃ y : ℤ, (m ≤ y ∧ (y : ℝ) ≤ m + L) ∧ ∃ x q,
      Hop (N ω) (W ω) a t y x q ∧ c < rew g b a t y x q + η * |dis ν a t y x| := by
  simp only [high, mem_iUnion, mem_reach hω hat, exists_prop]
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun x =>
    exists_congr fun q => ?_
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by linarith⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨by linarith,h₁⟩

/-- The first of the cuts τ i, i < j, counted downwards, at which E i occurs. -/
def first (E : ℕ → Set Ω) (j i : ℕ) : Set Ω := E i \ ⋃ k, ⋃ _ : i < k ∧ k < j, E k

omit [MeasurableSpace Ω] in
lemma first_disjoint (E : ℕ → Set Ω) {j i k : ℕ} (hi : i < j) (hk : k < j) (h : i ≠ k) :
    Disjoint (first E j i) (first E j k) := by
  refine disjoint_left.mpr fun ω h₁ h₂ => ?_
  rcases lt_or_gt_of_ne h with q | q
  · exact h₁.2 (mem_iUnion₂.mpr ⟨k,⟨q,hk⟩,h₂.1⟩)
  · exact h₂.2 (mem_iUnion₂.mpr ⟨i,⟨q,hi⟩,h₁.1⟩)

omit [MeasurableSpace Ω] in
lemma first_exists {E : ℕ → Set Ω} {j i : ℕ} (hi : i < j) {ω : Ω} (h : ω ∈ E i) :
    ∃ k, i ≤ k ∧ k < j ∧ ω ∈ first E j k := by
  classical
  let S := (Finset.range j).filter fun k => ω ∈ E k
  have ne : S.Nonempty := ⟨i,by simp [S,hi,h]⟩
  have hm := S.max'_mem ne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm
  refine ⟨S.max' ne,S.le_max' i (by simp [S,hi,h]),hm.1,hm.2,fun hk => ?_⟩
  obtain ⟨k,⟨h₁,h₂⟩,h₃⟩ := mem_iUnion₂.mp hk
  exact absurd (S.le_max' k (by simp [S,h₂,h₃])) (not_le.mpr h₁)

omit [MeasurableSpace Ω] in
lemma future_mono {a s : Time} (has : a ≤ s) :
    Future N W s ≤ Future N W a := by
  have e : futureField N W s = (fun (V : Field) => pick (max · s) s V) ∘ futureField N W a := by
    funext ω p u
    simp only [comp_apply, pick, futureField]
    rw [max_assoc, max_eq_left has]
    ring
  exact measurable_iff_comap_le.mp (e ▸ (pick_meas _ _).comp (comap_measurable _))

omit [MeasurableSpace Ω] in
lemma first_future {E : ℕ → Set Ω} {τ : ℕ → Time} (hτ : Monotone τ)
    (hE : ∀ i, MeasurableSet[Future N W (τ i)] (E i)) (j i : ℕ) :
    MeasurableSet[Future N W (τ i)] (first E j i) :=
  (hE i).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    future_mono (hτ hk.1.le) _ (hE k))

/-- **One stop.** The constants A and C do not contain M. -/
theorem one_stop (F : Facts g P N W b ν η B) : ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ M : ℝ, 24 ≤ M →
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ τ : ℕ → Time, Monotone τ → ∀ j, (τ j : ℝ) ≤ T → ∀ m : ℝ,
      let L := M * scale g P N W b T
      ∑ i ∈ Finset.range j,
        P (first (fun i => high g b ν η N W L m (A * L) (τ i) (τ j)) j i) ≤
          ENNReal.ofReal (C / M) := by
  obtain ⟨C₀,C₁,h₀,h₁,box⟩ := box_bound F
  refine ⟨C₀ + 1,4 * C₁,by linarith,by linarith,fun M hM => ?_⟩
  obtain ⟨T₀,hT₀,use⟩ := box M (by linarith)
  refine ⟨T₀,hT₀,fun T hT τ hτ j hj m => ?_⟩
  intro L
  have hT1 := hT₀.trans hT
  have hD := F.scale_pos hT1
  have hL : 0 < L := by positivity
  have hη := F.pos
  let sg (σ : Bool) : ℝ := if σ then η else -η
  have hsg (σ : Bool) : |sg σ| ≤ η := by cases σ <;> simp [sg, abs_of_pos hη]
  let T' (σ : Bool) : Set Ω := {ω | ∃ y : ℤ, m ≤ y ∧ y ≤ m + L ∧
    C₀ * L ≤ centred g b ν (sg σ) (N ω) (W ω) y (τ j)}
  let R (i : ℕ) (p : Bool × ℤ × ℤ) : Set Ω := ⋃ _ : m ≤ p.2.1 ∧ (p.2.1 : ℝ) ≤ m + L,
    reach N W (τ i) (τ j) p.2.1 p.2.2 (level g b (τ i) (τ j) p.2.1 p.2.2
      ((C₀ + 1) * L - sg p.1 * dis ν (τ i) (τ j) p.2.1 p.2.2))
  have key := stop_le F.sticky τ (Finset.range j)
    (A := fun i => first (fun i => high g b ν η N W L m ((C₀ + 1) * L) (τ i) (τ j)) j i)
    (T := T' true ∪ T' false) (R := R)
    (B := fun i p => low g b ν (sg p.1) N W (τ i) p.2.2 (-L))
    (fun i _ => first_future hτ (fun i => high_future _ _ _ _ _) j i)
    (fun i hi k hk h => first_disjoint _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) h)
    (fun i _ p => MeasurableSet.iUnion fun _ => reach_future _ _ _ _ _)
    (fun i _ p => low_past _ _ _) (fun i hi p => ?_) ?_ ?_
  · refine key.trans ?_
    have t (σ : Bool) : P (T' σ) ≤ ENNReal.ofReal (C₁ / M) := use T hT (τ j) hj m _ (hsg σ)
    calc _ ≤ 2 * (ENNReal.ofReal (C₁ / M) + ENNReal.ofReal (C₁ / M)) :=
          mul_le_mul_right ((measure_union_le _ _).trans (add_le_add (t _) (t _))) _
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  · have hi' : (τ i : ℝ) ≤ T := le_trans (NNReal.coe_le_coe.mpr (hτ (Finset.mem_range.mp hi).le)) hj
    calc _ ≤ P {ω | L ≤ |centred g b ν (sg p.1) (N ω) (W ω) p.2.2 (τ i)|} := by
          refine measure_mono_ae ?_
          filter_upwards [F.fine] with ω hω h
          have := (mem_low hω).mp h
          exact (by linarith : L ≤ -_).trans (neg_le_abs _)
      _ ≤ ENNReal.ofReal (12 * scale g P N W b T / L) := F.markov hT1 hi' (hsg _) _ hL
      _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff₀ hL (by norm_num)]
        have : 24 * scale g P N W b T ≤ L :=
          mul_le_mul_of_nonneg_right hM (by linarith)
        linarith
      _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · filter_upwards [F.fine] with ω hω i hi h _
    have hij := hτ (Finset.mem_range.mp hi).le
    obtain ⟨y,hy,x,q,hx,hq⟩ := (mem_high hω hij).mp h.1
    refine ⟨(decide (0 ≤ dis ν (τ i) (τ j) y x),y,x),mem_iUnion.mpr ⟨hy,?_⟩⟩
    refine (mem_reach hω hij).mpr ⟨q,?_,hx⟩
    have : sg (decide (0 ≤ dis ν (τ i) (τ j) y x)) * dis ν (τ i) (τ j) y x =
        η * |dis ν (τ i) (τ j) y x| := by
      by_cases k : 0 ≤ dis ν (τ i) (τ j) y x
      · simp [sg, k, abs_of_nonneg k]
      · simp [sg, k, abs_of_neg (not_le.mp k)]
    dsimp only
    rw [this]; linarith
  · filter_upwards [F.fine] with ω hω i hi _ hT' p hp
    have hij := hτ (Finset.mem_range.mp hi).le
    obtain ⟨hy,hp⟩ := mem_iUnion.mp hp
    obtain ⟨q,hq,hx⟩ := (mem_reach hω hij).mp hp
    refine (mem_low hω).mpr ?_
    by_contra hc
    obtain ⟨x',q',hx',e⟩ := centred_path (g := g) (b := b) (ν := ν) (θ := sg p.1) hω.1 (W ω)
      (τ i) p.2.2
    rw [e] at hc
    have top := centred_ge (g := g) (b := b) (ν := ν) (θ := sg p.1) hω.1 (hx.join hx' bot_le hij)
    rw [rew_add g b 0 (τ i) (τ j) p.2.1 p.2.2 x', dis_add ν 0 (τ i) (τ j) p.2.1 p.2.2 x'] at top
    have : ω ∈ T' p.1 := ⟨p.2.1,hy.1,hy.2,by nlinarith⟩
    refine hT' ?_
    cases hσ : p.1
    · rw [hσ] at this; exact .inr this
    · rw [hσ] at this; exact .inl this

end TetrominoDeposition.Mix.ZeroTails
