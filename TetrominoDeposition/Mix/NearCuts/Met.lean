/-
Le Chen. Proof of L:mix-cuts: a pair which meets the conditions at one
origin has the evidence of the conditional count at each good radius, and close to the time
face both of its starts are near the origin. Then the grid of centres in physical time, its
packing and the tests at one origin. This is the argument of `Exchange.CutsOrigin`,
`Exchange.CutsPack` and `Exchange.CutsTests` with the time divided by α. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Near
public import TetrominoDeposition.Mix.NearCuts.Read
public import TetrominoDeposition.Exchange.CutsOrigin

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Shells Shells.Count Exchange Exchange.Moments
open Variables (nearTime nearSite)
open Cell (AxisZ)

variable {X Y : AxisZ} {v ρ w b L₁ L₂ L₃ N R H σ ℓ τ τ' C α : ℝ} {x : ℤ} {L : Lists}

/-- The two paths at the common time, against the best offers at the starts. -/
lemma met_paths (hm : MetIn H σ ℓ τ τ' x L X) (h0 : 0 ≤ τ) :
    ∃ t : ℝ, t ∈ Ico τ τ' ∧ t ≤ H ∧ ∃ q : Bool → History, Early t (q false) (q true) ∧
      ∀ j, Contender (Count.whole H X) (Free (L.site j) (L.offer j)) σ (q j) ∧
        ∃ c, (q j).On none c ∧ time c = t ∧ |((q j).site c:ℝ)-x| ≤ ℓ := by
  obtain ⟨t,⟨ht,htN⟩,q,hE,hq⟩ := hm
  refine ⟨t,ht,htN,q,hE,fun k => ⟨contender_top.mp (hq k).1,Shells.before t,?_,rfl,?_⟩⟩
  · obtain ⟨⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩,-⟩ := hq k
    exact (Count.whole_on hw).mpr ⟨.inl rfl,h0.trans ht.1,htN⟩
  · obtain ⟨⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩,hn⟩ := hq k
    have := hn (Shells.before t) ((Count.whole_on hw).mpr ⟨.inl rfl,h0.trans ht.1,htN⟩) (by
      change (t:ℝ) ∈ Icc ((t:ℝ)-8*0) ((t:ℝ)+8*0)
      simp)
    change |_-(x:ℝ)| ≤ ℓ*1 at this
    rwa [mul_one] at this

/-- The evidence at a good radius. -/
lemma evidence_at (h : NearAt Y v ρ w b L₁ L₂ L₃ N R) (hY : Rel (-τ) x X Y)
    (hm : MetIn H σ ℓ τ τ' x L X) (hτ' : τ' ≤ τ+ρ) (hρ : 0 < ρ) (hw : 0 < w) (hb : 0 < b)
    (hi : 30*ρ ≤ τ) (hH : H ≤ N) (hs : ∀ j k, |((L.site j k - x:ℤ):ℝ)| ≤ R)
    (hσ : σ ≤ b) (hℓ : ℓ ≤ w) (hL₁ : 0 ≤ L₁) (h1 : L₁+2 ≤ C) (h2 : L₂ ≤ C) (h3 : L₃+2 ≤ C)
    {z : Centre} (z1 : τ-21*ρ ≤ z.1) (z2 : z.1+ρ ≤ τ-19*ρ) (z3 : |(x:ℝ)-z.2| ≤ 2*w) :
    Evidence v H ρ b w C z X L.rewards := by
  obtain ⟨t,ht,htH,q,hE,hq⟩ := met_paths hm (by linarith)
  exact evidence_of h hY hρ hw hb hi (ht.1.trans htH) hH z1 z2 z3 hL₁ h1 h2 h3 hσ hℓ
    ⟨ht.1,ht.2.le.trans hτ'⟩ hs hE hq

/-- At an origin within 30 ρ of the time face each path has its start near the origin. -/
lemma starts_at (h : NearAt Y v ρ w b L₁ L₂ L₃ N R) (hY : Rel (-τ) x X Y)
    (hm : MetIn H σ ℓ τ τ' x L X) (hτ' : τ' ≤ τ+ρ) (hρ : 0 < ρ) (h0 : 0 ≤ τ)
    (hi : τ ≤ 30*ρ) (hρH : ρ ≤ H) (hH : H ≤ N) (hs : ∀ j k, |((L.site j k - x:ℤ):ℝ)| ≤ R)
    (hσ : σ ≤ b) (hℓ : ℓ ≤ w) (j : Bool) : ∃ k, |(L.site j k:ℝ)-x| ≤ L₁*w := by
  obtain ⟨t,ht,htH,q,-,hq⟩ := met_paths hm h0
  obtain ⟨δ,hc⟩ := h.control hY h0 (ht.1.trans htH) hρ hρH hH (hs j) hσ hℓ (hq j).1
    ⟨ht.1,ht.2.le.trans hτ'⟩ (hq j).2
  obtain ⟨⟨_,⟨_,_,_,⟨hw,_,⟨_,_,⟨k,hk,_⟩,_⟩,_⟩,_⟩,_⟩,-⟩ := hq j
  have hon : (q j).On none (Shells.before 0) :=
    (Count.whole_on hw).mpr ⟨.inl rfl,le_rfl,hρ.le.trans hρH⟩
  have hn := hc.1 _ (carry_on hon) (by
    rw [nearTime,time_move,abs_le]
    change -(30*ρ) ≤ 0+-τ ∧ 0+-τ ≤ 30*ρ
    constructor <;> linarith)
  have hst : (q j).site (Shells.before 0) = (q j).start := by
    obtain ⟨hv,hf,-⟩ := hw
    have h := (CuttingPlanarity.cutting X).2.1 (q j) none hv (q j).first
      ⟨hv.1,le_rfl,hv.2.2.1⟩
    exact hf ▸ congrArg History.start h
  refine ⟨k,?_⟩
  rw [nearSite,carry_site,hst,← hk] at hn
  push_cast at hn
  exact hn

/-! ### The grid in physical time -/

/-- The centre of the pair (i,x) at the sticky radius r. -/
def place (α r W : ℝ) (i x : ℤ) : Centre := ((centre r W i x).1/α,(centre r W i x).2)

lemma place_time (hα : 0 < α) {r : ℝ} (hr : 0 < r) (W : ℝ) (i x : ℤ) :
    (i:ℝ)/α-21*(r/α) ≤ (place α r W i x).1 ∧ (place α r W i x).1+r/α ≤ (i:ℝ)/α-19*(r/α) := by
  obtain ⟨h1,h2⟩ := centre_time (W := W) hr i x
  have e (y c : ℝ) : y/α-c*(r/α) = (y-c*r)/α := by ring
  unfold place
  rw [e,e,← add_div]
  exact ⟨div_le_div_of_nonneg_right h1 hα.le,div_le_div_of_nonneg_right h2 hα.le⟩

lemma place_site {r W : ℝ} (hW : 1 ≤ W) (i x : ℤ) : |(x:ℝ)-(place α r W i x).2| ≤ 2*W := by
  have c1 := Int.ceil_lt_add_one W
  have c0 : 0 < (⌈W⌉:ℝ) := (by linarith : (0:ℝ) < W).trans_le (Int.le_ceil W)
  have e1 := Int.floor_le ((x:ℝ)/⌈W⌉)
  have e2 := Int.lt_floor_add_one ((x:ℝ)/⌈W⌉)
  rw [le_div_iff₀ c0] at e1
  rw [div_lt_iff₀ c0] at e2
  change |(x:ℝ)-⌈W⌉*⌊(x:ℝ)/⌈W⌉⌋| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/-- The grid of one radius, restricted to origins between 30r and N. -/
lemma place_packed (hα : 0 < α) {T r W : ℝ} (hr : 0 < r) (hW : 0 < W) (E : Finset Centre)
    (hE : ∀ z ∈ E, ∃ i x : ℤ, z = place α r W i x ∧ 30*r ≤ i ∧ (i:ℝ) ≤ T) :
    Packed (T/α) (r/α) W 4 (Subtype.val : ↥E → Centre) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨i,x,rfl,h1,h2⟩ := hE z hz
    obtain ⟨h3,h4⟩ := place_time hα hr W i x
    have h5 : 0 < r/α := div_pos hr hα
    have h6 : 30*(r/α) ≤ i/α := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hα.le
    have h7 : (i:ℝ)/α ≤ T/α := div_le_div_of_nonneg_right h2 hα.le
    constructor <;> linarith
  · intro a b
    have hw : (0:ℝ) < ⌈W⌉ := hW.trans_le (Int.le_ceil W)
    let A := ⌈(a*α+20*r)/r⌉
    let B := ⌈b/⌈W⌉⌉
    let G : Finset Centre := (({A,A+1} : Finset ℤ) ×ˢ ({B,B+1} : Finset ℤ)).image
      fun q => ((r*(q.1:ℝ)-20*r)/α,(⌈W⌉:ℝ)*q.2)
    have hG : G.card ≤ 4 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
    refine le_trans ?_ hG
    refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_) Subtype.val_injective.injOn
    obtain ⟨-,h1,h2⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,x,h3,-,-⟩ := hE z.1 z.2
    rw [h3] at h1 h2
    change (r*(⌊(i:ℝ)/r⌋:ℝ)-20*r)/α ∈ _ at h1
    change (⌈W⌉:ℝ)*(⌊(x:ℝ)/⌈W⌉⌋:ℝ) ∈ _ at h2
    have h4 := (le_div_iff₀ hα).mp h1.1
    have h5 := (div_le_iff₀ hα).mp h1.2
    rw [add_mul,div_mul_cancel₀ _ hα.ne'] at h5
    refine Finset.mem_image.mpr ⟨(⌊(i:ℝ)/r⌋,⌊(x:ℝ)/⌈W⌉⌋),Finset.mem_product.mpr ⟨?_,?_⟩,h3.symm⟩
    · exact near_multiple hr (by linarith) (by linarith)
    · exact near_multiple hw h2.1 (h2.2.trans (by linarith [Int.le_ceil W]))

/-- The failures of the tests at one pair are independent over the radii. -/
lemma place_indep (hα : 0 < α) {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (hμ : Diameter.ClockLaw μ) {W : ℕ → ℝ} {ξ : ℝ} {G : ℕ → Centre → Set AxisZ} {J : Finset ℕ}
    (hG : ∀ j ∈ J, Tests μ (2^j/α) (W j) ξ (G j)) (i x : ℤ) :
    iIndepSet (fun j : ↥J => (G j.val (place α (2^j.val) (W j.val) i x))ᶜ) μ := by
  let z (j : ↥J) := place α (2^j.val) (W j.val) i x
  let Q (j : ↥J) := Common.box (z j).1 (z j).2 (2^j.val/α) (W j.val)
  have hg (j : ↥J) := hG j.val j.2 (z j)
  let g (j : ↥J) : AxisZ → ℝ := (G j.val (z j))ᶜ.indicator 1
  have ap {j k : ℕ} (h : j < k) : (place α (2^k) (W k) i x).1+2^k/α ≤
      (place α (2^j) (W j) i x).1 := by
    have := div_le_div_of_nonneg_right (centre_apart h (W j) (W k) i x) hα.le
    rwa [add_div] at this
  have hi : iIndepFun g μ := by
    refine hμ.separate _ Q (fun j => lt_add_of_pos_right _ (by positivity)) ?_ g
      (fun j => measurable_one.indicator (hg j).1.compl) ?_
    · intro j k hjk
      rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => hjk (Subtype.ext h)) with h | h
      · exact .inr (.inl (ap h))
      · exact .inl (ap h)
    · intro j X Y hX hY hl
      have := (hg j).2.1 X Y hX hY hl
      have h : X ∈ G j.val (z j) ↔ Y ∈ G j.val (z j) := Iff.of_eq this
      by_cases hx' : X ∈ G j.val (z j)
      · simp [g,hx',h.mp hx']
      · simp [g,hx',mt h.mpr hx']
  have he (j : ↥J) : (G j.val (z j))ᶜ = g j ⁻¹' {1} := by
    ext X; by_cases h : X ∈ G j.val (z j) <;> simp [g,indicator,h]
  rw [iIndepSet_iff_meas_biInter fun j => (hg j).1.compl]
  intro s
  have := hi.measure_inter_preimage_eq_mul s (sets := fun _ => {1})
    (fun _ _ => measurableSet_singleton _)
  simpa only [he] using this

/-- Outside probability 2^q ξ^m fewer than m of the q tests at one pair fail. -/
theorem place_rare (hα : 0 < α) {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (hμ : Diameter.ClockLaw μ) {W : ℕ → ℝ} {ξ : ℝ} {G : ℕ → Centre → Set AxisZ} {J : Finset ℕ}
    (hG : ∀ j ∈ J, Tests μ (2^j/α) (W j) ξ (G j)) (i x : ℤ) (m : ℕ) :
    μ {X | ∃ T : Finset ↥J, m ≤ T.card ∧
      ∀ j ∈ T, X ∉ G j.val (place α (2^j.val) (W j.val) i x)} ≤
      2^J.card * ENNReal.ofReal ξ^m := by
  have h := many_failures (place_indep hα hμ hG i x) Finset.univ (ξ := ENNReal.ofReal ξ)
    (fun j _ => by
      have hj := hG j.val j.2 (place α (2^j.val) (W j.val) i x)
      rw [← ofReal_measureReal,probReal_compl_eq_one_sub hj.1]
      exact ENNReal.ofReal_le_ofReal (by linarith [hj.2.2])) m
  rw [Finset.card_univ,Fintype.card_coe] at h
  refine (measure_mono ?_).trans h
  rintro X ⟨T,hT,hX⟩
  exact ⟨T,Finset.subset_univ _,hT,hX⟩

end TetrominoDeposition.Mix.NearCuts
