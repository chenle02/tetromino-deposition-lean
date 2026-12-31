/-
Le Chen. Step D closed: the two exclusions of L:power-return, clauses 2 and 3 of the
statement, by a union over the outputs and the grid windows. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnHeight
public import TetrominoDeposition.Cell.PowerReturnSpeed
public import TetrominoDeposition.Cell.PowerReturnChance
public import TetrominoDeposition.Cell.PowerReturnCount

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert Rate

universe u

/-- The outputs within w of i and the grid windows of a slab of L units. -/
def places (i : ℤ) (w L : ℕ) : Finset (ℤ × ℕ × ℕ) :=
  (Finset.Icc (i - w) (i + w) ×ˢ Finset.range (L+1) ×ˢ Finset.range (L+1)).filter
    fun p => p.2.1 ≤ p.2.2

lemma mem_places {i y : ℤ} {w L a b : ℕ} (hy : |(y:ℝ) - i| ≤ w) (hab : a ≤ b) (hb : b ≤ L) :
    (y,a,b) ∈ places i w L := by
  have hy' : |y - i| ≤ (w:ℤ) := by exact_mod_cast hy
  obtain ⟨h₁,h₂⟩ := abs_le.1 hy'
  simp only [places, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  omega

lemma places_window {i : ℤ} {w L : ℕ} {p : ℤ × ℕ × ℕ} (hp : p ∈ places i w L) :
    p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ L := by
  simp only [places, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hp
  omega

lemma places_card (i : ℤ) (w L : ℕ) :
    ((places i w L).card : ℝ) ≤ (2*(w:ℝ)+1) * ((L:ℝ)+1)^2 := by
  have a : (places i w L).card ≤ (2*w+1) * ((L+1) * (L+1)) := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    omega
  calc ((places i w L).card : ℝ) ≤ (((2*w+1) * ((L+1) * (L+1)) : ℕ) : ℝ) := by exact_mod_cast a
    _ = _ := by push_cast; ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {I : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- A union over finitely many places. -/
lemma union_chance {ι : Type*} (T : Finset ι) (E : ι → Set Ω) {A : Set Ω} {e : ℝ}
    (hE : ∀ p ∈ T, P (E p) ≤ ENNReal.ofReal e)
    (hA : ∀ᵐ ω ∂P, ω ∈ A → ∃ p ∈ T, ω ∈ E p) : P A ≤ ENNReal.ofReal (T.card * e) := by
  calc P A ≤ P (⋃ p ∈ T, E p) := by
        refine measure_mono_ae ?_
        filter_upwards [hA] with ω h hω
        obtain ⟨p,hp,hE⟩ := h hω
        exact mem_iUnion₂.2 ⟨p,hp,hE⟩
    _ ≤ ∑ p ∈ T, P (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal e := Finset.sum_le_sum hE
    _ = ENNReal.ofReal (T.card * e) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- The speed at slope 0 is at most 288, on every clock space. -/
lemma speed_le (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    velocity P N (marks ∘ B) 0 ≤ 288 := by
  have a := ((commonVelocity (cellLaw α) (cell_interacts hα) Ω P N (marks ∘ B)
    (cell_inputs h)).2.2.2.2 0).2
  rw [abs_zero, add_zero, mul_one] at a
  linarith [Real.exp_one_lt_d9]

/-- One output and one grid window: the flat height exceeds by g, up to the
rounding, with chance at most exp(−L I(x)) when g − 2v is at least x L. -/
lemma place_chance (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) (s₀ : Time)
    {i : ℤ} {w L : ℕ} (hL : 1 ≤ L) {g x : ℝ} (hx : 0 < x)
    (hg : x * L ≤ g - 2 * velocity P N (marks ∘ B) 0) {p : ℤ × ℕ × ℕ} (hp : p ∈ places i w L) :
    P {ω | velocity P N (marks ∘ B) 0 * ((p.2.2 - p.2.1 : ℕ) : ℝ) +
          (g - 2 * velocity P N (marks ∘ B) 0) ≤
        FlatScore (N ω) (B ω) (s₀ + (p.2.1 : Time)) (s₀ + (p.2.2 : Time)) p.1} ≤
      ENNReal.ofReal (Real.exp (-(L * I x))) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hG := (mul_pos hx hL').trans_le hg
  obtain ⟨hab,hbL⟩ := places_window hp
  refine (window_chance hI h s₀ hab hbL hG p.1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hxG := (le_div_iff₀ hL').2 hg
  have := hI.2.2.1 (mem_Ici.2 hx.le) (mem_Ici.2 (hx.le.trans hxG)) hxG
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this hL'.le))

/-- Clause 3: one path that earns v times its duration plus 3 b L. -/
theorem exceeds_chance (hT : TwoRouteDisjointCert) (hα : 0 < (α:ℝ)) (hI : RateBasics.{u} α I)
    (h : MarkedClocks α P N B) (s₀ : Time) (i : ℤ) {w L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b)
    (hbL : 115200 ≤ b * L)
    (hK : ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ Real.exp (0.11 * L * I b)) :
    P {ω | Exceeds (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ (L : Time) i w (3 * b * L)} ≤
      ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  have hv := speed_le h hα
  refine (union_chance (places i w L) _
    (fun p hp => place_chance hI h s₀ hL (g := 3 * b * L) (x := 2*b) (by linarith)
      (by linarith) hp) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · filter_upwards [search_event h.1, grid_quiet h s₀] with ω hω hq hmem
    obtain ⟨y,a,c,hy,hac,hcL,hs⟩ := exceeds_height hT hω.1 hq (speed_nonneg h hα) hmem
    exact ⟨(y,a,c),mem_places hy hac hcL,hs⟩
  · have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have hI0 : 0 ≤ I b := by
      have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 hb.le) hb.le
      rwa [hI.2.1] at this
    have h2 := rate_double hI.2.2.2.1 hI.2.1 hb
    have hK1 : (1:ℝ) ≤ (2*(w:ℝ)+1) * ((L:ℝ)+1)^2 := by
      have a : (1:ℝ) ≤ 2*(w:ℝ)+1 := by linarith [(Nat.cast_nonneg w : (0:ℝ) ≤ w)]
      have c : (1:ℝ) ≤ ((L:ℝ)+1)^2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le a c
    calc ((places i w L).card : ℝ) * Real.exp (-(L * I (2*b)))
        ≤ Real.exp (0.11 * L * I b) * Real.exp (-(L * (2 * I b))) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_left h2 hL'.le))) (Real.exp_pos _).le (Real.exp_pos _).le
          exact (places_card i w L).trans ((le_self_pow₀ hK1 (by norm_num)).trans hK)
      _ = Real.exp (0.11 * L * I b + -(L * (2 * I b))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1.75 * L * I b)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg hL'.le hI0]

/-- Clause 2: two paths on disjoint launches, each earning v times its duration
plus 0.995 b L. -/
theorem twice_chance (hD : PowerDisjoint.{u}) (hT : TwoRouteDisjointCert) (hα : 0 < (α:ℝ))
    (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) (s₀ : Time) (i : ℤ) {w L : ℕ}
    (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b) (hd : I (2*b) ≤ 8 * I b) (hbL : 115200 ≤ b * L)
    (hK : ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ Real.exp (0.11 * L * I b)) :
    P {ω | ExceedsTwice (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ (L : Time) i w
        (0.995 * b * L)} ≤ ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  obtain ⟨v,hve⟩ : ∃ v, v = velocity P N (marks ∘ B) 0 := ⟨_,rfl⟩
  have hv : v ≤ 288 := hve ▸ speed_le h hα
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  -- the integer threshold of a place
  obtain ⟨z,hz⟩ : ∃ z : ℤ × ℕ × ℕ → ℤ,
      ∀ p, z p = ⌈v * ((p.2.2 - p.2.1 : ℕ) : ℝ) + (0.995 * b * L - 2*v)⌉ := ⟨_,fun _ => rfl⟩
  have one : ∀ p ∈ places i w L,
      P {ω | (z p : ℝ) ≤ FlatScore (N ω) (B ω) (s₀ + (p.2.1 : Time)) (s₀ + (p.2.2 : Time)) p.1} ≤
        ENNReal.ofReal (Real.exp (-(0.93 * L * I b))) := by
    intro p hp
    refine (measure_mono fun ω hω => ?_).trans ((place_chance hI h s₀ hL (g := 0.995 * b * L)
      (x := 0.99*b) (by linarith) (by rw [← hve]; linarith) hp).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · change _ ≤ _
      rw [← hve]
      refine le_trans ?_ (mem_ofPred.1 hω)
      rw [hz]
      exact Int.le_ceil _
    · have := mul_le_mul_of_nonneg_left (rate_below hI.2.2.2.1 hb hd) hL'.le
      linarith
  rw [← hve]
  refine (union_chance (places i w L ×ˢ places i w L)
    (fun p => {ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
      Cert (N ω) (B ω) p.1.1 (s₀ + (p.1.2.1 : Time)) (s₀ + (p.1.2.2 : Time)) (z p.1) S₁ ∧
      Cert (N ω) (B ω) p.2.1 (s₀ + (p.2.2.1 : Time)) (s₀ + (p.2.2.2 : Time)) (z p.2) S₂})
    (e := Real.exp (-(0.93 * L * I b)) * Real.exp (-(0.93 * L * I b)))
    (fun p hp => ?_) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 hp
    have o₁ : s₀ + (p.1.2.1 : Time) ≤ s₀ + (p.1.2.2 : Time) := by
      have := (places_window h₁).1
      gcongr
    have o₂ : s₀ + (p.2.2.1 : Time) ≤ s₀ + (p.2.2.2 : Time) := by
      have := (places_window h₂).1
      gcongr
    refine (hD α hα p.1.1 p.2.1 _ _ _ _ o₁ o₂ (z p.1) (z p.2) Ω P N B h).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (one _ h₁) (one _ h₂)
  · filter_upwards [search_event h.1, grid_quiet h s₀] with ω hω hq hmem
    obtain ⟨y₁,y₂,a₁,c₁,a₂,c₂,hy₁,hy₂,h₁,k₁,h₂,k₂,T₁,T₂,hdis,C₁,C₂⟩ :=
      twice_cert hT hω.1 hq (hve ▸ speed_nonneg h hα) hmem
    refine ⟨((y₁,a₁,c₁),(y₂,a₂,c₂)),
      Finset.mem_product.2 ⟨mem_places hy₁ h₁ k₁,mem_places hy₂ h₂ k₂⟩,T₁,T₂,hdis,?_,?_⟩
    · rw [hz]; exact C₁
    · rw [hz]; exact C₂
  · rw [Finset.card_product, Nat.cast_mul, ← Real.exp_add]
    have hc := places_card i w L
    have hcc : ((places i w L).card : ℝ) * (places i w L).card ≤ Real.exp (0.11 * L * I b) := by
      refine le_trans ?_ hK
      rw [sq]
      exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right hcc (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring

/-- Step D: clauses 2 and 3 with one constant, chosen before the gain, the width
and the clock space. The width is at most the length of the slab. -/
theorem exclusions (hD : PowerDisjoint.{u}) (hT : TwoRouteDisjointCert) (hα : 0 < (α:ℝ))
    (hI : RateBasics.{u} α I) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ D : ℝ, 4 ≤ D → ∀ b : ℝ, 0 < b → b ≤ 1 →
      I (2*b) ≤ 8 * I b → ∀ w L : ℕ, (w:ℝ) ≤ L → C₁ * b^(-D) ≤ L → ∀ (s₀ : Time) (i : ℤ)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      P {ω | ExceedsTwice (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ (L : Time) i w
          (0.995 * b * L)} ≤ ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) ∧
      P {ω | Exceeds (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ (L : Time) i w (3 * b * L)} ≤
        ENNReal.ofReal (Real.exp (-(1.75 * L * I b))) := by
  obtain ⟨c,hc,hlow⟩ := hI.2.2.2.2
  obtain ⟨C₁,hC,hcount⟩ := count_absorb hc
  refine ⟨C₁,hC,fun D hD4 b hb hb1 hd w L hw hL s₀ i Ω _ P _ N B h => ?_⟩
  obtain ⟨h1,hbL,hK⟩ := hcount D hD4 b hb hb1 w L hw hL
  have hK' := hK.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlow b hb hb1)
    (show (0:ℝ) ≤ 0.11 * L by positivity)))
  exact ⟨twice_chance hD hT hα hI h s₀ i h1 hb hd hbL hK',
    exceeds_chance hT hα hI h s₀ i h1 hb hbL hK'⟩

end Return

end TetrominoDeposition.Cell
