/-
Le Chen. Proof of SiteReturn, the tests of one slab: the connection at the small tolerance on
the whole slab, and the sets W and U built from the test G. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteReturnChance
public import TetrominoDeposition.Cell.SiteReturnNumbers

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Return Slab

universe u

namespace SiteReturn

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : Ω → Counts} {M : Ω → Bits}

/-- The connections on the whole slab at the tolerance b/(10⁵(1+v)). -/
theorem connection_at {D₄ C₄ c₄ κ b T : ℝ} {w' ℓ : ℕ} (hα : 0 < (α:ℝ)) (hD₄ : 0 < D₄)
    (hC₄ : 1 ≤ C₄) (hc₄ : 0 < c₄)
    (hconn : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ℓ : Time, C₄ * ε^(-D₄) ≤ (ℓ:ℝ) →
      ∀ W : ℝ, 0 ≤ W → W ≤ c₄ * ε^2 * ℓ → ∀ (s₀ : Time) (i : ℤ),
      ∃ F : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ i (C₄ * ℓ)) F ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let v := velocity P N (marks ∘ M) 0
          P.real {ω | fieldOf (N ω) (M ω) ∈ F} ≤ C₄ * Real.exp (-(c₄ * ε^D₄ * ℓ)) ∧
          ∀ᵐ ω ∂P, fieldOf (N ω) (M ω) ∉ F → ConnectedSlab (N ω) (M ω) v s₀ ℓ i W ε C₄)
    (hκ : κ = 1/(10^5*289)) (hb : 0 < b) (hb1 : b ≤ 1) (h₁ : C₄ * (κ*b)^(-D₄) ≤ ℓ)
    (h₂ : (w':ℝ) + 1 ≤ c₄ * (κ*b)^2 * ℓ) (hT : 2*T ≤ c₄ * (κ*b)^D₄ * ℓ)
    (hcl : MarkedClocks α μ N M) (s₀ : Time) (x : ℤ) :
    ∃ U : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ x (C₄ * ((ℓ:Time):ℝ))) U ∧
      μ.real {ω | fieldOf (N ω) (M ω) ∈ U} ≤ C₄ * Real.exp (-(2*T)) ∧
      ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ U →
        ConnectedSlab (N ω) (M ω) (velocity μ N (marks ∘ M) 0) s₀ ℓ x (w'+1)
          (b / (10^5 * (1 + velocity μ N (marks ∘ M) 0))) C₄ := by
  have hv0 : 0 ≤ velocity μ N (marks ∘ M) 0 := speed_nonneg hcl hα
  have hv1 : velocity μ N (marks ∘ M) 0 ≤ 288 := speed_le hcl hα
  generalize hv : velocity μ N (marks ∘ M) 0 = v at hv0 hv1 ⊢
  have hℓc : (((ℓ:ℕ):Time):ℝ) = ℓ := NNReal.coe_natCast ℓ
  have hκb : 0 < κ * b := mul_pos (by rw [hκ]; positivity) hb
  generalize hε' : b / (10^5 * (1+v)) = ε
  have hε : κ * b ≤ ε := by
    rw [← hε', hκ, one_div, inv_mul_eq_div]
    gcongr
    linarith
  have hε0 : 0 < ε := hκb.trans_le hε
  have hε1 : ε ≤ 1 := by
    rw [← hε']
    refine (div_le_one (by positivity)).2 ?_
    linarith
  obtain ⟨U,hU,hUp⟩ := hconn ε hε0 hε1 (ℓ:Time) (by
      rw [hℓc]
      refine le_trans ?_ h₁
      have := Real.rpow_le_rpow_of_nonpos hκb hε (show -D₄ ≤ 0 by linarith)
      gcongr) (w'+1) (by positivity) (by
      rw [hℓc]
      refine h₂.trans ?_
      gcongr) s₀ x
  obtain ⟨p,c⟩ := hUp Ω μ N M hcl
  rw [hv] at c
  refine ⟨U,hU,p.trans ?_,c⟩
  rw [hℓc]
  have : c₄ * (κ*b)^D₄ * ℓ ≤ c₄ * ε^D₄ * ℓ := by gcongr
  have := hT.trans this
  gcongr

/-- The test G of the slab of length ℓ = a + c, from a return on c and a connection on a. -/
theorem joined_test {D₄ C₄ c₄ b δ J X : ℝ} {w w' a c ℓ : ℕ} (hc₄ : 0 < c₄)
    (hconn : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ℓ : Time, C₄ * ε^(-D₄) ≤ (ℓ:ℝ) →
      ∀ W : ℝ, 0 ≤ W → W ≤ c₄ * ε^2 * ℓ → ∀ (s₀ : Time) (i : ℤ),
      ∃ F : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ i (C₄ * ℓ)) F ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let v := velocity P N (marks ∘ M) 0
          P.real {ω | fieldOf (N ω) (M ω) ∈ F} ≤ C₄ * Real.exp (-(c₄ * ε^D₄ * ℓ)) ∧
          ∀ᵐ ω ∂P, fieldOf (N ω) (M ω) ∉ F → ConnectedSlab (N ω) (M ω) v s₀ ℓ i W ε C₄)
    (hret : ∀ (r : Time) (i : ℤ), ∃ F : Set ClockField, IsLocal (box (r + (c:Time)) c i w) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        Real.exp (-(1.1 * ((c:Time):ℝ) * J)) ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ F} ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ F →
          ∃ q : ℤ, Returns (N ω) (B ω) r c i w q ∧
            (velocity P N (marks ∘ B) 0 + b) * ((c:Time):ℝ) ≤ q)
    (hac : a + c = ℓ) (hX : c * J ≤ X) (ha : C₄ ≤ a) (ha' : 2*C₄ ≤ c₄ * a) (hw : w ≤ w')
    (hC : C₄ * a ≤ w') (hd : δ * ℓ ≤ c₄ * a) (hr : (1 + b) * a ≤ 0.03 * b * ℓ)
    (s₀ : Time) (x : ℤ) :
    ∃ G : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ x w') G ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        Real.exp (-(1.1*X)) / 2 ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ G} ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ G → ∀ z : ℤ, |(z:ℝ) - x| ≤ δ * ((ℓ:Time):ℝ) →
          ∃ q : ℤ, Reaches (N ω) (B ω) s₀ ℓ x z w' q ∧
            (velocity P N (marks ∘ B) 0 + 0.97 * b) * ((ℓ:Time):ℝ) ≤ q := by
  have hℓc : (((ℓ:ℕ):Time):ℝ) = ℓ := NNReal.coe_natCast ℓ
  have hacast : (((a:ℕ):Time):ℝ) = a := NNReal.coe_natCast a
  have hccast : (((c:ℕ):Time):ℝ) = c := NNReal.coe_natCast c
  have hac' : (a:ℝ) + c = ℓ := by exact_mod_cast hac
  have eℓ : (a:Time) + (c:Time) = (ℓ:Time) := by exact_mod_cast hac
  obtain ⟨G,hG,hGp⟩ := base_test.{u} (α := α) (s₀ := s₀) (a := (a:Time)) (c := (c:Time)) (x := x)
    (w := w) (w' := w') (b := b) (C₄ := C₄) (c₄ := c₄) (d := δ * ((ℓ:Time):ℝ))
    (p₁ := Real.exp (-(1.1*X))) (by
      obtain ⟨F,hF,hP⟩ := hret (s₀ + a) x
      refine ⟨F,hF,fun Ω' _ P' _ N' B' h' => ?_⟩
      obtain ⟨g₁,g₂⟩ := hP Ω' P' N' B' h'
      refine ⟨le_trans (Real.exp_le_exp.2 ?_) g₁,g₂⟩
      rw [hccast]; linarith) (by
      obtain ⟨F,hF,hP⟩ := hconn 1 one_pos le_rfl (a:Time)
        (by rw [Real.one_rpow, mul_one, hacast]; exact ha) (c₄ * ((a:Time):ℝ)) (by positivity)
        (by rw [one_pow, mul_one]) s₀ x
      refine ⟨F,hF,fun Ω' _ P' _ N' B' h' => ?_⟩
      obtain ⟨g₁,g₂⟩ := hP Ω' P' N' B' h'
      refine ⟨g₁.trans ?_,g₂⟩
      rw [Real.one_rpow, mul_one, hacast, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (c₄ * (a:ℝ))]) hc₄.le hw
    (by rw [hacast]; exact hC) (by rw [hℓc, hacast]; exact hd)
    (by rw [hacast, hccast, hac']; exact hr)
  simp only [eℓ] at hG hGp
  exact ⟨G,hG,hGp⟩

/-- W is the test G without the fields of one local set V, for every end z. -/
theorem tests_of_base {s₀ : Time} {x : ℤ} {w w' ℓ : ℕ} {b J X CI A C₄ T Z δ E : ℝ}
    {G : Set ClockField} (hcl : MarkedClocks α μ N M)
    (hG : IsLocal (box (s₀ + ℓ) ℓ x w') G)
    (hGp : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      Real.exp (-(1.1*X)) / 2 ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ G} ∧
      ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ G → ∀ z : ℤ, |(z:ℝ) - x| ≤ δ * ((ℓ:Time):ℝ) →
        ∃ q : ℤ, Reaches (N ω) (B ω) s₀ ℓ x z w' q ∧
          (velocity P N (marks ∘ B) 0 + 0.97 * b) * ((ℓ:Time):ℝ) ≤ q)
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ i : ℤ,
      P {ω | Exceeds (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ ℓ i w (3 * b * ((ℓ:Time):ℝ))} ≤
        ENNReal.ofReal (Real.exp (-(1.75*X))))
    (hcon : ∃ U : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ x (C₄ * ((ℓ:Time):ℝ))) U ∧
      μ.real {ω | fieldOf (N ω) (M ω) ∈ U} ≤ C₄ * Real.exp (-(2*T)) ∧
      ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ U →
        ConnectedSlab (N ω) (M ω) (velocity μ N (marks ∘ M) 0) s₀ ℓ x (w'+1)
          (b / (10^5 * (1 + velocity μ N (marks ∘ M) 0))) C₄)
    (hXJ : X = ℓ * J) (hX : 10^5 ≤ X) (hXC : X ≤ CI * ℓ) (hCI : 0 < CI) (hA : A = 1.75*CI + 1)
    (hC₄ : 1 ≤ C₄) (hw₁ : ((2*w'+1 : ℕ):ℝ) ≤ 2*X^2) (hw₂ : ((2*w'+1 : ℕ):ℝ) ≤ ℓ) (hℓ : (4:ℝ) ≤ ℓ)
    (hT : 2*C₄ ≤ T) (h₁ : Z ≤ X/4) (h₂ : Z ≤ T) (hZ : δ^E * ℓ ≤ Z) :
    ∃ (W : ℤ → Set ClockField) (U : Set ClockField),
      (∀ z : ℤ, |(z:ℝ) - x| ≤ δ * ((ℓ:Time):ℝ) →
        IsLocal (box (s₀ + ℓ) ℓ x ((297*A + C₄) * ((ℓ:Time):ℝ))) (W z) ∧
        Wins (W z) (velocity μ N (marks ∘ M) 0) s₀ ℓ x z w' b) ∧
      IsLocal (box (s₀ + ℓ) ℓ x ((297*A + C₄) * ((ℓ:Time):ℝ))) U ∧
      μ {ω | fieldOf (N ω) (M ω) ∈ U} ≤ ENNReal.ofReal (Real.exp (-(δ^E * ((ℓ:Time):ℝ)))) ∧
      ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ U →
        Suitable μ N M (fun _ => J) W (velocity μ N (marks ∘ M) 0) s₀ ℓ x w' b (297*A + C₄)
          (δ * ((ℓ:Time):ℝ)) ω := by
  have hℓc : (((ℓ:ℕ):Time):ℝ) = ℓ := NNReal.coe_natCast ℓ
  have hA1 : 1 ≤ A := by linarith
  let Y := A * ℓ
  let k := ⌈73*Y⌉₊
  have hY : (ℓ:ℝ) ≤ Y := le_mul_of_one_le_left (by linarith) hA1
  have hk := (Nat.ceil_lt_add_one (show 0 ≤ 73*Y by linarith)).le
  obtain ⟨V,hV,hwin,hVp⟩ := SiteReturn.win_set.{u} (v := velocity μ N (marks ∘ M) 0) (b := b)
    (g := (velocity μ N (marks ∘ M) 0 + 0.97*b) * ((ℓ:Time):ℝ)) (d := δ * ((ℓ:Time):ℝ)) hcl
    (show 0 < Y by linarith) (hℓc.trans_le hY) (Nat.le_ceil (73*Y)) hG
    (e₂ := ENNReal.ofReal (Real.exp (-(1.7*X)))) (by
      intro Ω' _ P' _ N' B' h'
      have e := congrFun (velocity_same h' hcl) 0
      have g := (hGp Ω' P' N' B' h').2
      have g' := hex Ω' P' N' B' h'
      rw [e] at g g'
      refine ⟨g,(exceeds_wide g').trans ?_⟩
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (starts_cost hX hw₁))
  have hdeep : ((2*w'+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Y)) ≤
      ENNReal.ofReal (Real.exp (-(1.7*X))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g₁ : ((2*w'+1 : ℕ):ℝ) ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp (ℓ:ℝ)]
    refine (mul_le_mul_of_nonneg_right g₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : Y = 1.75*(CI*ℓ) + ℓ := by dsimp only [Y]; rw [hA]; ring
    linarith
  have hVe : μ {ω | fieldOf (N ω) (M ω) ∈ V} ≤ ENNReal.ofReal (3 * Real.exp (-(1.7*X))) := by
    refine hVp.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hdeep)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 3 = 3 by norm_num]
    ring
  have hGμ : ENNReal.ofReal (Real.exp (-(1.2*X)) + Real.exp (-(1.2*X))) ≤
      μ {ω | fieldOf (N ω) (M ω) ∈ G} := by
    refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ (hGp Ω μ N M hcl).1)
    rw [show -(1.1*X) = 0.1*X + -(1.2*X) by ring, Real.exp_add]
    have g := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ Real.exp (0.1*X) by
      linarith [Real.add_one_le_exp (0.1*X)]) (Real.exp_pos (-(1.2*X))).le
    linarith
  have has : s₀ ≤ s₀ + (ℓ:Time) := le_self_add
  have hGs := hG
  have hVs := hV
  rw [Slab.box_strip] at hGs hVs
  obtain ⟨U₁,hU₁,hU₁p,hU₁f⟩ := fresh_bound hcl has hGs hVs (Real.exp_pos _).le (Real.exp_pos _)
    hGμ hVe
  obtain ⟨U₂,hU₂,hU₂p,hU₂c⟩ := hcon
  have hrad : (w':ℝ) + 4*k ≤ (297*A + C₄) * ((ℓ:Time):ℝ) := by
    rw [hℓc]
    have g₁ : (w':ℝ) ≤ ℓ := by push_cast at hw₂; linarith [show (0:ℝ) ≤ w' from w'.cast_nonneg]
    have g₅ : (ℓ:ℝ) ≤ C₄*ℓ := le_mul_of_one_le_left (by linarith) hC₄
    dsimp only [k, Y] at hk hY ⊢
    linarith
  have wide : ∀ {R : ℝ}, R ≤ (297*A + C₄) * ((ℓ:Time):ℝ) → ∀ p : Tag,
      box (s₀ + ℓ) ℓ x R p ⊆ box (s₀ + ℓ) ℓ x ((297*A + C₄) * ((ℓ:Time):ℝ)) p := fun hR p =>
    box_mono le_rfl (by rw [sub_self, abs_zero, zero_add]; exact hR) p
  have hGw := hG.mono (wide (le_trans (by
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith) hrad))
  have hVw := hV.mono (wide hrad)
  have hU₁w := (show IsLocal (box (s₀ + ℓ) ℓ x (w' + 4*k)) U₁ by
    rw [Slab.box_strip]; exact hU₁).mono (wide hrad)
  have hU₂w := hU₂.mono (wide (mul_le_mul_of_nonneg_right (show C₄ ≤ 297*A + C₄ by linarith)
    (NNReal.coe_nonneg _)))
  refine ⟨fun _ => G \ V,U₁ ∪ U₂,fun z hz => ⟨?_,fun n B hn hq hf => ?_⟩,hU₁w.union hU₂w,?_,?_⟩
  · obtain ⟨S₁,m₁,rfl⟩ := hGw
    obtain ⟨S₂,m₂,rfl⟩ := hVw
    exact ⟨S₁ \ S₂,m₁.diff m₂,rfl⟩
  · have g := hwin n B hn hq hf
    exact ⟨g.1 z hz,g.2⟩
  · refine (measure_union_le _ _).trans ((add_le_add hU₁p (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top _ _) (by positivity) |>.2 hU₂p)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hℓc]
    exact (bad_total (by linarith) h₁ hT h₂).trans (Real.exp_le_exp.2 (by linarith))
  · filter_upwards [hU₁f,hU₂c] with ω h₁ h₂ hω
    refine ⟨connected_mono (by linarith) (h₂ fun g => hω (.inr g)),fun z _ => ?_⟩
    have g := h₁ fun g => hω (.inl g)
    have e : near x w' = {z : ℤ | |z - x| ≤ (w':ℤ)} := by
      ext z; simp only [near, mem_ofPred_eq]; exact_mod_cast Iff.rfl
    rw [e] at g
    rw [hℓc, show -(1.2 * ℓ * J) = -(1.2*X) by rw [hXJ]; ring]
    exact g

end SiteReturn

end TetrominoDeposition.Cell
