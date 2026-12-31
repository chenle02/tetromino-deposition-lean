/-
Le Chen. Proof of `ZeroTails`, step 8: the upper tail on a time grid. Down to the first
stop the reward is of order L minus η/2 times the displacement. The past after the stop is
independent and has the same bound at an earlier age. The sum over the boxes is finite and the stop
is rare, so the bound goes on by induction, with a constant that does not depend on the grid.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical ZeroRays ZeroScore

section Events

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ}

/-- There is a path from y to x. -/
def hits (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (y x : ℤ) : Set Ω :=
  ⋃ c : ℕ, reach N W a t y x (-c)

lemma mem_hits {ω : Ω} (hω : Fine (N ω) (W ω)) {a t : Time} (hat : a ≤ t) {y x : ℤ} :
    ω ∈ hits N W a t y x ↔ ∃ q, Hop (N ω) (W ω) a t y x q := by
  simp only [hits, mem_iUnion, reach_iff hω.1 hω.2 hat]
  constructor
  · rintro ⟨-,q,-,h⟩; exact ⟨q,h⟩
  · rintro ⟨q,h⟩
    obtain ⟨c,hc⟩ := exists_nat_gt (-q)
    exact ⟨c,q,by linarith,h⟩

/-- In the window (a,t] the paths from the sites up to R move by at most one site and collect noise
at most one, and some path collects more than -2. -/
def calm (N : Ω → Counts) (W : Ω → Noise) (R : ℕ) (a t : Time) : Set Ω :=
  ⋂ z : ℤ, ⋂ _ : |(z : ℝ)| ≤ R,
    ((⋂ x : ℤ, ⋂ _ : 1 < |(x : ℝ) - z|, (hits N W a t z x)ᶜ) ∩ ⋂ x : ℤ, (reach N W a t z x 1)ᶜ) ∩
      ⋃ x : ℤ, reach N W a t z x (-2)

lemma mem_calm {ω : Ω} (hω : Fine (N ω) (W ω)) {R : ℕ} {a t : Time} (hat : a ≤ t) :
    ω ∈ calm N W R a t ↔ ∀ z : ℤ, |(z : ℝ)| ≤ R →
      (∀ x q, Hop (N ω) (W ω) a t z x q → |(x : ℝ) - z| ≤ 1 ∧ q ≤ 1) ∧
        ∃ x q, Hop (N ω) (W ω) a t z x q ∧ -2 < q := by
  simp only [calm, mem_iInter, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_hits hω hat,
    reach_iff hω.1 hω.2 hat]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨⟨h₁,h₂⟩,x,q,h₃,h₄⟩
    refine ⟨fun x q h => ⟨?_,?_⟩,x,q,h₄,h₃⟩
    · by_contra k; exact h₁ x (not_le.mp k) ⟨q,h⟩
    · by_contra k; exact h₂ x ⟨q,not_le.mp k,h⟩
  · rintro ⟨h₁,x,q,h₂,h₃⟩
    exact ⟨⟨fun x hx ⟨q,h⟩ => absurd (h₁ x q h).1 (not_le.mpr hx),
      fun x ⟨q,hq,h⟩ => absurd (h₁ x q h).2 (not_le.mpr hq)⟩,x,q,h₃,h₂⟩

lemma hits_past {a t s : Time} (hat : a ≤ t) (hts : t ≤ s) (y x : ℤ) :
    MeasurableSet[Past N W s] (hits N W a t y x) :=
  MeasurableSet.iUnion fun _ => reach_past hat hts y x _

lemma calm_past {a t s : Time} (hat : a ≤ t) (hts : t ≤ s) (R : ℕ) :
    MeasurableSet[Past N W s] (calm N W R a t) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (hits_past hat hts _ _).compl).inter
      (MeasurableSet.iInter fun _ => (reach_past hat hts _ _ _).compl)).inter
        (MeasurableSet.iUnion fun _ => reach_past hat hts _ _ _)

/-- The grid below τ i is calm, and all paths from y at the age τ i stay in [-R,R] at the grid. -/
def tame (N : Ω → Counts) (W : Ω → Noise) (R : ℕ) (τ : ℕ → Time) (i : ℕ) (y : ℤ) : Set Ω :=
  (⋂ k : ℕ, ⋂ _ : k < i, calm N W R (τ k) (τ (k+1))) ∩
    ⋂ k : ℕ, ⋂ _ : k ≤ i, ⋂ x : ℤ, ⋂ _ : (R : ℝ) < |(x : ℝ)|, (hits N W (τ k) (τ i) y x)ᶜ

lemma tame_past {τ : ℕ → Time} (hτ : Monotone τ) (R i : ℕ) (y : ℤ) :
    MeasurableSet[Past N W (τ i)] (tame N W R τ i y) :=
  (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    calm_past (hτ k.le_succ) (hτ hk) R).inter
  (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (hits_past (hτ hk) le_rfl _ _).compl)

lemma mem_tame {ω : Ω} (hω : Fine (N ω) (W ω)) {R i : ℕ} {τ : ℕ → Time} (hτ : Monotone τ) {y : ℤ} :
    ω ∈ tame N W R τ i y ↔ (∀ k < i, ω ∈ calm N W R (τ k) (τ (k+1))) ∧
      ∀ k ≤ i, ∀ x q, Hop (N ω) (W ω) (τ k) (τ i) y x q → |(x : ℝ)| ≤ R := by
  simp only [tame, mem_inter_iff, mem_iInter, mem_compl_iff]
  refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk =>
    forall_congr' fun x => ?_
  rw [mem_hits hω (hτ hk)]
  constructor
  · intro h q hq
    by_contra c; exact h (not_le.mp c) ⟨q,hq⟩
  · rintro h hx ⟨q,hq⟩
    exact absurd (h q hq) (not_le.mpr hx)

/-- A tame output passes this on to every site that its paths visit. -/
lemma tame_next {ω : Ω} (hω : Fine (N ω) (W ω)) {R i j : ℕ} {τ : ℕ → Time} (hτ : Monotone τ)
    (hij : i ≤ j) {y x : ℤ} {q : ℝ} (h : ω ∈ tame N W R τ j y)
    (hx : Hop (N ω) (W ω) (τ i) (τ j) y x q) : ω ∈ tame N W R τ i x := by
  obtain ⟨h₁,h₂⟩ := (mem_tame hω hτ).mp h
  exact (mem_tame hω hτ).mpr ⟨fun k hk => h₁ k (hk.trans_le hij),fun k hk z q' hz =>
    h₂ k (hk.trans hij) z _ (hx.join hz (hτ hk) (hτ hij))⟩

/-- Some tame output in the box [m,m+L] at the age τ i has a path to the grid with reward plus
η/2 |d| above c. -/
def tall (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (W : Ω → Noise) (R : ℕ) (τ : ℕ → Time) (L : ℝ)
    (i : ℕ) (m c : ℝ) : Set Ω :=
  ⋃ y : ℤ, ⋃ _ : m ≤ y ∧ (y : ℝ) ≤ m + L, tame N W R τ i y ∩ ⋃ k : ℕ, ⋃ _ : k ≤ i, ⋃ x : ℤ,
    reach N W (τ k) (τ i) y x (level g b (τ k) (τ i) y x (c - η / 2 * |dis ν (τ k) (τ i) y x|))

lemma tall_past {τ : ℕ → Time} (hτ : Monotone τ) (R : ℕ) (L : ℝ) (i : ℕ) (m c : ℝ) :
    MeasurableSet[Past N W (τ i)] (tall g b ν η N W R τ L i m c) :=
  MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => (tame_past hτ R i y).inter
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun hk => MeasurableSet.iUnion fun _ =>
      reach_past (hτ hk) le_rfl _ _ _)

lemma mem_tall {ω : Ω} (hω : Fine (N ω) (W ω)) {R i : ℕ} {τ : ℕ → Time} (hτ : Monotone τ)
    {L m c : ℝ} : ω ∈ tall g b ν η N W R τ L i m c ↔ ∃ y : ℤ, (m ≤ y ∧ (y : ℝ) ≤ m + L) ∧
      ω ∈ tame N W R τ i y ∧ ∃ k ≤ i, ∃ x q, Hop (N ω) (W ω) (τ k) (τ i) y x q ∧
        c < rew g b (τ k) (τ i) y x q + η / 2 * |dis ν (τ k) (τ i) y x| := by
  simp only [tall, mem_iUnion, mem_inter_iff, exists_prop]
  refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun k => and_congr_right fun hk => exists_congr fun x => ?_
  rw [mem_reach hω (hτ hk)]
  refine exists_congr fun q => ?_
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by linarith⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨by linarith,h₁⟩

/-- One calm cell changes the reward plus η|d| by at most c₀. -/
lemma cell_change (hη1 : η ≤ 1) {a t : Time} (hat : a ≤ t) (ht : (t : ℝ) - a ≤ 1)
    {z x : ℤ} {q : ℝ} (hx : |(x : ℝ) - z| ≤ 1) (hq : q ≤ 1) :
    rew g b a t z x q + η * |dis ν a t z x| ≤ 2 + |b| + |g b| + |ν| := by
  have h0 : (0 : ℝ) ≤ (t : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat)
  have h₁ : b * ((x : ℝ) - z) ≤ |b| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx)
  have h₂ : -(((t : ℝ) - a) * g b) ≤ |g b| := (neg_le_abs _).trans (by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  have h₃ : |dis ν a t z x| ≤ 1 + |ν| := by
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  have h₄ : η * |dis ν a t z x| ≤ 1 + |ν| :=
    (mul_le_of_le_one_left (abs_nonneg _) hη1).trans h₃
  simp only [rew]; linarith

/-- **Before the stop.** If no path from the box is high at the grid cuts above τ k, the reward down
to τ k plus η|d| is at most c plus one cell. -/
lemma before_stop {ω : Ω} (hω : Fine (N ω) (W ω)) {R i k : ℕ} {τ : ℕ → Time} (hτ : Monotone τ)
    (step : ∀ i, (τ (i+1) : ℝ) - τ i ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) {L m c : ℝ} (hc : 0 ≤ c)
    (hk : k < i) (no : ∀ l, k < l → l < i → ω ∉ high g b ν η N W L m c (τ l) (τ i))
    {y z : ℤ} (hy : m ≤ y ∧ (y : ℝ) ≤ m + L) (ht : ω ∈ tame N W R τ i y) {q : ℝ}
    (hz : Hop (N ω) (W ω) (τ k) (τ i) y z q) :
    rew g b (τ k) (τ i) y z q + η * |dis ν (τ k) (τ i) y z| ≤ c + (2 + |b| + |g b| + |ν|) := by
  obtain ⟨z',q₁,q₂,h₁,h₂,rfl⟩ := hz.split (hτ k.le_succ) (hτ hk)
  obtain ⟨t₁,t₂⟩ := (mem_tame hω hτ).mp ht
  have hz' := t₂ (k+1) hk z' q₁ h₁
  obtain ⟨c₁,c₂⟩ := ((mem_calm hω (hτ k.le_succ)).mp (t₁ k hk) z' hz').1 z q₂ h₂
  have cell := cell_change (g := g) (b := b) (ν := ν) hη1 (hτ k.le_succ) (step k) c₁ c₂
  have up : rew g b (τ (k+1)) (τ i) y z' q₁ + η * |dis ν (τ (k+1)) (τ i) y z'| ≤ c := by
    rcases Nat.lt_or_ge (k+1) i with h | h
    · by_contra hn
      exact no (k+1) k.lt_succ_self h
        ((mem_high hω (hτ hk)).mpr ⟨y,hy,z',q₁,h₁,not_le.mp hn⟩)
    · obtain rfl : k + 1 = i := le_antisymm hk h
      obtain ⟨rfl,rfl⟩ := hop_self h₁
      simpa [rew, dis] using hc
  have tri := abs_add_le (dis ν (τ (k+1)) (τ i) y z') (dis ν (τ k) (τ (k+1)) z' z)
  rw [rew_add g b (τ k) (τ (k+1)) (τ i) y z' z, dis_add ν (τ k) (τ (k+1)) (τ i) y z' z]
  nlinarith [mul_le_mul_of_nonneg_left tri hη]

end Events

/-- The sum over the boxes. -/
def boxSum (η : ℝ) : ℝ≥0∞ := ∑' l : ℤ, ENNReal.ofReal (Real.exp (-(η / 2 * |(l : ℝ)|)))

lemma boxSum_lt {η : ℝ} (hη : 0 < η) : boxSum η < ∞ := by
  have s : Summable fun l : ℤ => Real.exp (-(η / 2 * |(l : ℝ)|)) := by
    have r : Summable fun k : ℕ => Real.exp (-(η / 2 * k)) := by
      have := summable_geometric_of_lt_one (Real.exp_pos (-(η / 2))).le
        (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
      refine this.congr fun k => ?_
      rw [← Real.exp_natCast_mul]; congr 1; ring
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using r
    · simpa using r
  rw [boxSum, ← ENNReal.ofReal_tsum_of_nonneg (fun l => (Real.exp_pos _).le) s]
  exact ENNReal.ofReal_lt_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- **The upper tail on a grid.** M, A and T₀ do not depend on the grid and on R. -/
theorem upper_grid (F : Facts g P N W b ν η B) : ∃ A M T₀ : ℝ, 0 ≤ A ∧ 24 ≤ M ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ (R : ℕ) (τ : ℕ → Time), Monotone τ → (∀ i, (τ (i+1) : ℝ) - τ i ≤ 1) →
      ∀ i, (τ i : ℝ) ≤ T → ∀ m c : ℝ,
        let L := M * scale g P N W b T
        P (tall g b ν η N W R τ L i m c) ≤ ENNReal.ofReal (Real.exp (A - c / L)) := by
  obtain ⟨A,C,hA,hC,stop⟩ := one_stop F
  set c₀ := 2 + |b| + |g b| + |ν| with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hη := F.pos
  have hη1 := F.small
  set S := (boxSum η).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : boxSum η = ENNReal.ofReal S := (ENNReal.ofReal_toReal (boxSum_lt hη).ne).symm
  set K := Real.exp (A + c₀ + 1) * S with hK
  have hK0 : 0 ≤ K := by positivity
  set M := max 24 (C * K) with hM
  have hM24 : 24 ≤ M := le_max_left _ _
  have hMK : C / M * K ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]; exact le_max_right _ _
  obtain ⟨T₀,hT₀,stop⟩ := stop M hM24
  refine ⟨A,M,T₀,by linarith,hM24,hT₀,fun T hT R τ hτ step i => ?_⟩
  have hT1 := hT₀.trans hT
  have hD := F.scale_pos hT1
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi m c L
    have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) hD
    have hL : 0 < L := by linarith
    rcases le_or_gt c (A * L) with hcA | hcA
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      rw [sub_nonneg, div_le_iff₀ hL]; exact hcA
    let E (k : ℕ) := high g b ν η N W L m (A * L) (τ k) (τ i)
    let m' (k : ℕ) (l : ℤ) : ℝ := m + ν * ((τ i : ℝ) - τ k) + l * L
    let c' (l : ℤ) : ℝ := c - A * L - c₀ - η / 2 * L + η / 2 * |(l : ℝ)| * L
    have cover : ∀ᵐ ω ∂P, ω ∈ tall g b ν η N W R τ L i m c →
        ω ∈ ⋃ k ∈ Finset.range i, ⋃ l : ℤ,
          first E i k ∩ tall g b ν η N W R τ L k (m' k l) (c' l) := by
      filter_upwards [F.fine] with ω hω h
      obtain ⟨y,hy,ht,k₁,hk₁,x,q,hx,hq⟩ := (mem_tall hω hτ).mp h
      have d0 := abs_nonneg (dis ν (τ k₁) (τ i) y x)
      have hlt : k₁ < i := by
        refine lt_of_le_of_ne hk₁ ?_
        rintro rfl
        obtain ⟨rfl,rfl⟩ := hop_self hx
        simp only [rew, dis, sub_self, mul_zero, zero_mul, add_zero, abs_zero] at hq
        nlinarith
      have hE : ω ∈ E k₁ := (mem_high hω (hτ hk₁)).mpr ⟨y,hy,x,q,hx,by nlinarith⟩
      obtain ⟨k,h₁k,hki,hf⟩ := first_exists hlt hE
      obtain ⟨z,q₁,q₂,hz,hx₂,rfl⟩ := hx.split (hτ h₁k) (hτ hki.le)
      have bs := before_stop hω hτ step hη.le hη1 (c := A * L) (by positivity) hki
        (fun l h₁ h₂ h₃ => hf.2 (mem_iUnion₂.mpr ⟨l,⟨h₁,h₂⟩,h₃⟩)) hy ht hz
      set d₁ := dis ν (τ k) (τ i) y z with hd₁
      set l : ℤ := ⌊((z : ℝ) - m - ν * ((τ i : ℝ) - τ k)) / L⌋ with hl
      have l₁ : (l : ℝ) * L ≤ (z : ℝ) - m - ν * ((τ i : ℝ) - τ k) := by
        rw [← le_div_iff₀ hL]; exact Int.floor_le _
      have l₂ : (z : ℝ) - m - ν * ((τ i : ℝ) - τ k) < (l + 1) * L := by
        rw [← div_lt_iff₀ hL]; exact Int.lt_floor_add_one _
      have far : |(l : ℝ)| * L - L ≤ |d₁| := by
        have e : d₁ = (z : ℝ) - y - ν * ((τ i : ℝ) - τ k) := rfl
        rcases abs_cases (l : ℝ) with ⟨h,-⟩ | ⟨h,-⟩
        · rw [h]; refine le_trans ?_ (le_abs_self _); rw [e]; linarith [hy.2]
        · rw [h]; refine le_trans ?_ (neg_le_abs _); rw [e]; linarith [hy.1]
      refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hki,mem_iUnion.mpr ⟨l,hf,?_⟩⟩
      refine (mem_tall hω hτ).mpr ⟨z,⟨?_,?_⟩,tame_next hω hτ hki.le ht hz,k₁,h₁k,x,q₂,hx₂,?_⟩
      · simp only [m']; linarith
      · simp only [m']; linarith
      · rw [rew_add g b (τ k₁) (τ k) (τ i) y z x, dis_add ν (τ k₁) (τ k) (τ i) y z x] at hq
        have tri := abs_add_le d₁ (dis ν (τ k₁) (τ k) z x)
        have f' := mul_le_mul_of_nonneg_left far (by linarith : 0 ≤ η / 2)
        have t' := mul_le_mul_of_nonneg_left tri (by linarith : 0 ≤ η / 2)
        simp only [c']
        rw [← hc₀] at bs
        linarith
    have part (k : ℕ) (hk : k ∈ Finset.range i) :
        P (⋃ l : ℤ, first E i k ∩ tall g b ν η N W R τ L k (m' k l) (c' l)) ≤
          P (first E i k) * ENNReal.ofReal (Real.exp (A - c / L) * K) := by
      have hki := Finset.mem_range.mp hk
      have hkT : (τ k : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (hτ hki.le)).trans hi
      calc _ ≤ ∑' l : ℤ, P (first E i k ∩ tall g b ν η N W R τ L k (m' k l) (c' l)) :=
            measure_iUnion_le _
        _ ≤ ∑' l : ℤ, P (first E i k) * (ENNReal.ofReal (Real.exp (A - c / L) *
            Real.exp (A + c₀ + 1)) * ENNReal.ofReal (Real.exp (-(η / 2 * |(l : ℝ)|)))) := by
          refine tsum_le_tsum fun l => ?_
          rw [future_past F.sticky (τ k) (first_future hτ (fun k => high_future _ _ _ _ _) i k)
            (tall_past hτ R L k _ _)]
          refine mul_le_mul_right ((ih k hki hkT _ _).trans ?_) _
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have e : c' l / L = c / L - A - c₀ / L - η / 2 + η / 2 * |(l : ℝ)| := by
            simp only [c']; field_simp
          have h₁ : c₀ / L ≤ c₀ := div_le_self hc₀0 hL1
          change A - c' l / L ≤ _
          rw [e]; linarith
        _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          change P _ * (_ * boxSum η) = _
          rw [hS, ← ENNReal.ofReal_mul (by positivity), hK, mul_assoc]
    calc _ ≤ P (⋃ k ∈ Finset.range i, ⋃ l : ℤ,
          first E i k ∩ tall g b ν η N W R τ L k (m' k l) (c' l)) := measure_mono_ae cover
      _ ≤ ∑ k ∈ Finset.range i, P (first E i k) * ENNReal.ofReal (Real.exp (A - c / L) * K) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum part)
      _ = (∑ k ∈ Finset.range i, P (first E i k)) *
          ENNReal.ofReal (Real.exp (A - c / L) * K) := (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal (C / M) * ENNReal.ofReal (Real.exp (A - c / L) * K) :=
        mul_le_mul_left (stop T hT τ hτ i hi m) _
      _ = ENNReal.ofReal (Real.exp (A - c / L) * (C / M * K)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le hMK)

end TetrominoDeposition.Mix.ZeroTails
