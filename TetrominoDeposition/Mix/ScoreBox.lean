/-
Le Chen. Proof of `LowerScoresSupplyEvery`, seventh part: the best end
site for a score, and the test of the box. One of the sites within the reach of the paths
carries its share of the chance of the score. The event that the best path from there has this
score is then read in a box, at every start and for the mirror image, by one test for all
diagrams with the fraction (`box_event_every`). Only long paths are lost. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreJoin
public import TetrominoDeposition.Mix.ReturnSecond
public import TetrominoDeposition.Mix.ReturnChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

universe v

/-! ### The chance of a score between two sites -/

section Chance

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The best path from x at the age a to y at the age a + p has a score in [z,z+1). -/
def scoreAt (a p : ℝ) (x y z : ℤ) : Set S :=
  {ω | ∃ q, X.HasScore a p 0 x y ω q ∧ ((z:ℝ) ≤ q ∧ q < z + 1)}

lemma scoreAt_null {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (x y z : ℤ) :
    NullMeasurableSet (scoreAt X a p x y z) X.law :=
  ((X.past_sees Speed.lineInput.{v} ha hp le_rfl).test
    (Speed.AffineTails.kernelInput_of_model X Speed.lineInput.{v}) ha hp 0 x y
      (fun q => (z:ℝ) ≤ q ∧ q < z + 1)).nullSet (X.clock_cut Speed.lineInput.{v} (a+p)).1

/-- The chance is the same in every diagram with the fraction. -/
lemma chance_same {T : Type v} [MeasurableSpace T] {Y : Diagram T} (e : Y.α = X.α) (a p : Time)
    (x y z : ℤ) : Y.law (scoreAt Y a p x y z) = X.law (scoreAt X a p x y z) := by
  obtain ⟨S₀,_,X₀,e₀,h⟩ := canonical X
  have k {U : Type v} [MeasurableSpace U] (V : Diagram U) (hV : V.α = X.α) :
      V.law (scoreAt V a p x y z) = X₀.law (scoreAt X₀ a p x y z) := by
    obtain ⟨f,hf,he⟩ := h U V hV
    have ed : X₀.d = V.d := by unfold Diagram.d; rw [hV, e₀]
    rw [← hf.measure_preimage (scoreAt_null X₀ a.coe_nonneg p.coe_nonneg x y z)]
    refine measure_congr ?_
    filter_upwards [he,(Bridge.stickyBridge U V).2,
      hf.quasiMeasurePreserving.ae (Bridge.stickyBridge S₀ X₀).2] with ω h1 h2 h3
    have e1 : eClocks X₀ (f ω) = eClocks V ω := congrArg Prod.fst h1
    have e2 : sNoise X₀ (f ω) = sNoise V ω := congrArg Prod.snd h1
    have s2 := (h2.2 a p y 0).2 x
    have s3 := (h3.2 a p y 0).2 x
    rw [e1, e2, ed] at s3
    refine exists_congr fun q => and_congr_left fun _ => ?_
    exact (s2 q).trans (s3 q).symm
  rw [k Y e, k X rfl]

/-- The mirror image of a diagram. -/
def flipped (X : Diagram S) : Diagram S :=
  { X with
    N := reflectCounts ∘ X.N
    B := reflectBits ∘ X.B
    clocks := reflect_inputs X.clocks }

/-- The chance is the same for x and for -x. -/
lemma chance_mirror (p : Time) (x z : ℤ) :
    X.law (scoreAt X (0:Time) p (-x) 0 z) = X.law (scoreAt X (0:Time) p x 0 z) := by
  rw [← chance_same X (Y := flipped X) rfl 0 p (-x) 0 z]
  change X.law _ = X.law _
  congr 1
  ext ω
  refine exists_congr fun q => and_congr_left fun _ => exists_congr fun k => ?_
  have h : passage ((flipped X).N ω) (marks ((flipped X).B ω)) (X.slab (0:Time) p).val.1
      (X.slab (0:Time) p).val.2 (-x) 0 =
      passage (X.N ω) (marks (X.B ω)) (X.slab (0:Time) p).val.1 (X.slab (0:Time) p).val.2 x 0 := by
    change passage (reflectCounts (X.N ω)) (marks (reflectBits (X.B ω))) _ _ _ _ = _
    rw [reflect_passage, neg_neg, neg_zero]
  refine and_congr ?_ ?_
  · change passage ((flipped X).N ω) (marks ((flipped X).B ω)) (X.slab (0:Time) p).val.1
      (X.slab (0:Time) p).val.2 (-x) 0 = _ ↔ _
    rw [h]
  · simp only [zero_mul, add_zero]
    exact Iff.rfl

/-- **One chance for all starts, both signs and all diagrams with the fraction.** -/
theorem chance_every {T : Type v} [MeasurableSpace T] {Y : Diagram T} (hY : Y.α = X.α)
    (s p : Time) (x y z : ℤ) {e : ℤ} (he : e = 1 ∨ e = -1) :
    Y.law.real (scoreAt Y s p (y + e * x) y z) = X.law.real (scoreAt X 0 p x 0 z) := by
  have h := slab_test_law (Speed.AffineTails.kernelInput_of_model Y Speed.lineInput.{v}) s.2 p.2
    0 (e * x) y (fun q => (z:ℝ) ≤ q ∧ q < z + 1)
  rw [add_comm y]
  refine h.trans ?_
  have m : X.law (scoreAt X (0:Time) p (e * x) 0 z) = X.law (scoreAt X (0:Time) p x 0 z) := by
    rcases he with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, chance_mirror]
  have k := congrArg ENNReal.toReal ((chance_same X hY 0 p (e * x) 0 z).trans m)
  rw [NNReal.coe_zero] at k
  exact k

end Chance

/-! ### The best site -/

/-- **The best end site.** A whole score u whose tilted mass on E is at least τ is reached, on E,
by paths of reach at most L only. One start x within L carries its share of the chance. -/
theorem best_site {S : Type v} [MeasurableSpace S] (X : Diagram S) {p θ τ : ℝ} (hp : 0 ≤ p)
    (hθ : 0 ≤ θ) {L : ℕ} {u : ℤ} {E : Set S} (mE : MeasurableSet E)
    (hE : ∀ᵐ ω ∂X.law, ω ∈ E → ⌊X.score 0 p 0 0 ω⌋ = u ∧ ω ∉ farPath X p L)
    (hτ : τ ≤ (X.law.tilted fun ω => θ * X.score 0 p 0 0 ω).real E) :
    ∃ x : ℤ, |(x:ℝ)| ≤ L ∧
      τ * (∫ ω, Real.exp (θ * X.score 0 p 0 0 ω) ∂X.law) * Real.exp (-(θ * (u + 1))) ≤
        (2 * L + 1) * X.law.real (scoreAt X 0 p x 0 u) := by
  let G := X.score 0 p 0 0
  let Z := ∫ ω, Real.exp (θ * G ω) ∂X.law
  have iG := score_exp X hp θ
  have Z0 : 0 < Z := integral_exp_pos iG
  have mass : τ * Z ≤ X.law.real E * Real.exp (θ * (u + 1)) := by
    have t : (X.law.tilted fun ω => θ * G ω).real E =
        (∫ ω in E, Real.exp (θ * G ω) ∂X.law) / Z := by
      rw [measureReal_def, tilted_apply_eq_ofReal_integral' _ mE, ENNReal.toReal_ofReal
        (integral_nonneg fun _ => by positivity), integral_div]
    have b : ∫ ω in E, Real.exp (θ * G ω) ∂X.law ≤ X.law.real E * Real.exp (θ * (u + 1)) := by
      refine (setIntegral_mono_on_ae iG.integrableOn (integrableOn_const (measure_ne_top _ _)) mE
        (g := fun _ => Real.exp (θ * (u + 1))) ?_).trans_eq (by simp)
      filter_upwards [hE] with ω h hω
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ)
      rw [← (h hω).1]
      exact (Int.lt_floor_add_one _).le
    rw [t, le_div_iff₀ Z0] at hτ
    exact hτ.trans b
  have cover : X.law.real E ≤ ∑ x ∈ rowSites 0 L, X.law.real (scoreAt X 0 p x 0 u) := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (measureReal_biUnion_finset_le (μ := X.law) (rowSites 0 L)
        fun x => scoreAt X 0 p x 0 u)
    filter_upwards [hE,search_event X.clocks.1] with ω h hω hh
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 0 p 0 0
    obtain ⟨h1,h2⟩ := h hh
    refine mem_iUnion₂.mpr ⟨x,mem_row.mpr ?_,_,hx,?_⟩
    · rw [Int.cast_zero, sub_zero]
      exact not_lt.mp fun k => h2 ⟨x,_,hx,Or.inl k⟩
    · rw [← h1]
      exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have card : (((rowSites 0 L).card : ℕ) : ℝ) = 2 * L + 1 := by rw [row_card]; push_cast; ring
  have pos : (0:ℝ) < 2 * L + 1 := by positivity
  obtain ⟨x,hx,le⟩ := Finset.exists_le_of_sum_le (s := rowSites 0 L)
    (f := fun _ => X.law.real E / (2 * L + 1)) (g := fun x => X.law.real (scoreAt X 0 p x 0 u))
    ⟨0,mem_row.mpr (by simp)⟩ (by
      rw [Finset.sum_const, nsmul_eq_mul, card, mul_div_cancel₀ _ pos.ne']
      exact cover)
  refine ⟨x,by simpa using mem_row.mp hx,?_⟩
  rw [div_le_iff₀ pos, mul_comm] at le
  refine le_trans ?_ le
  refine (mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-! ### The test of the box -/

/-- A path with a score in [z,z+1) and at most J steps. -/
def shortHit (d : ℝ) (n : Counts) (w : Noise) (a b : Time) (y x z : ℤ) (J : ℕ) : Prop :=
  ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w a true b y c x q ∧ (z:ℝ) ≤ q ∧ q < z + 1 ∧
    c.length ≤ J

/-- The best path is short, or there is a long path. -/
lemma hit_or_long {S : Type v} [MeasurableSpace S] (X : Diagram S) (s m : Time) (x y z : ℤ)
    {W : ℝ} (hW : 0 ≤ W) (J : ℕ) : ∀ᵐ ω ∂X.law, ω ∈ scoreAt X s m x y z →
      shortHit X.d (eClocks X ω) (sNoise X ω) s (s + m) y x z J ∨
        LongRoute (eClocks X ω) (sNoise X ω) s (s + m) y W J := by
  filter_upwards [(Bridge.stickyBridge S X).2] with ω h
  rintro ⟨q,hq,h1,h2⟩
  obtain ⟨⟨⟨c,x',q'⟩,⟨r,rfl⟩,e⟩,-⟩ := ((h.2 s m y 0).2 x q).mp hq
  have r : NoiseRoute X.d (eClocks X ω) (sNoise X ω) s true (s + m) y c x' q' := r
  have e : q' = q := by simpa using e
  subst e
  rcases le_or_gt c.length J with hc | hc
  · exact Or.inl ⟨c,q',r,h1,h2,hc⟩
  · obtain ⟨q₁,r₁⟩ := r.unpaid
    exact Or.inr ⟨y,s,c,x',q₁,by simpa using hW,⟨le_rfl,le_self_add⟩,r₁,hc⟩

/-- **One test for every diagram.** At every start, in every slab of length m and for both signs, a
test of the sites within D m of the start gives a path with the displacement e x and a score in
[z,z+1). Its chance is that of the best path, up to exp(-K m). -/
theorem one_test {S : Type v} [MeasurableSpace S] (X : Diagram S) {m D : ℕ} (hm : 1 ≤ m) {K R : ℝ}
    (hD : K + 12 ≤ D) (hR : (D:ℝ) * m ≤ R) (x z : ℤ) {e : ℤ} (he : e = 1 ∨ e = -1) (s : Time)
    (y : ℤ) :
    ∃ F : Set (closeSites y R → Time → ℕ × ℝ), MeasurableSet F ∧
      X.law.real (scoreAt X 0 m x 0 z) - Real.exp (-(m * K)) ≤
        (fieldLaw X).real {p | fieldBox y R s m p ∈ F} ∧
      EveryField X fun p => fieldBox y R s m p ∈ F → ∃ (l : List ℤ) (q : ℝ),
        NoiseRoute X.d p.1 p.2 s true (s + m) y l (y + e * x) q ∧ (z:ℝ) ≤ q ∧ q < z + 1 := by
  have := fieldLaw_prob X
  let π := X.law.real (scoreAt X 0 m x 0 z)
  have π1 : π ≤ 1 := measureReal_le_one
  let Fail : Counts → Noise → Prop := fun n w => ¬ ∃ (l : List ℤ) (q : ℝ),
    NoiseRoute X.d n w s true (s + m) y l (y + e * x) q ∧ (z:ℝ) ≤ q ∧ q < z + 1
  let Bad : Counts → Noise → Prop := fun n w =>
    ¬ shortHit X.d n w s (s + m) y (y + e * x) z (D*m)
  have bound (T : Type v) [MeasurableSpace T] (Q : Diagram T) (hQ : Q.α = X.α) :
      Q.law {ω | Bad (eClocks Q ω) (sNoise Q ω)} ≤
        ENNReal.ofReal (1 - π + Real.exp (-(m * K))) := by
    have ed : Q.d = X.d := by unfold Diagram.d; rw [hQ]
    have c : Q.law.real (scoreAt Q s m (y + e * x) y z) = π := by
      simpa using chance_every X hQ s m x y z he
    have no : Q.law (scoreAt Q s m (y + e * x) y z)ᶜ = ENNReal.ofReal (1 - π) := by
      rw [← c, ← probReal_compl_eq_one_sub₀ (scoreAt_null Q s.coe_nonneg m.cast_nonneg _ _ _),
        ofReal_measureReal]
    have far := long_chance (Bridge.stickyBridge T Q).1.toStickyNoise s m D 0 y hm m.zero_le hD
    rw [ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le, ← no]
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl far))
    filter_upwards [hit_or_long Q s m (y + e * x) y z (W := ((0:ℕ):ℝ)) (by simp) (D*m)]
      with ω h hB
    by_cases k : ω ∈ scoreAt Q s m (y + e * x) y z
    · rw [ed] at h
      exact Or.inr ((h k).resolve_left hB)
    · exact Or.inl k
  have move (n n' : Counts) (w w' : Noise) (hn : good n) (hn' : good n')
      (hw : ∀ i, IsCadlag (w i)) (hw' : ∀ i, IsCadlag (w' i))
      (h : SameInBox (closeSites y R) s (s + m) n n' w w') (hF : Fail n w) : Bad n' w' := by
    rintro ⟨c,q,r,h1,h2,hc⟩
    refine hF ⟨c,q,r.boxed h.symm hn'.1 hn.1 hw' hw le_rfl le_self_add le_rfl fun v hv => ?_,h1,h2⟩
    have a : |(v:ℝ) - y| ≤ c.length := by exact_mod_cast hv
    have b : (c.length:ℝ) ≤ D * m := by exact_mod_cast hc
    exact (a.trans b).trans hR
  obtain ⟨F,mF,le,good'⟩ := box_event_every X (closeSites y R)
    (show s ≤ s + (m:Time) from le_self_add) bound move
  refine ⟨Fᶜ,mF.compl,?_,fun T _ Y hY => ?_⟩
  · have h := ENNReal.toReal_le_of_le_ofReal
      (by linarith [Real.exp_pos (-(m * K))] : 0 ≤ 1 - π + Real.exp (-(m * K))) le
    have k := probReal_compl_eq_one_sub (μ := fieldLaw X) (fieldBox_meas y R s m mF)
    change _ ≤ (fieldLaw X).real (fieldBox y R s m ⁻¹' F)ᶜ
    rw [k]
    change (fieldLaw X).real (fieldBox y R s m ⁻¹' F) ≤ _ at h
    linarith
  · filter_upwards [good' T Y hY] with ω hω hK
    exact not_not.mp (hω hK)

/-! ### Both together -/

/-- The entry of the list for a whole score u. The constants c and H come before the fraction. A
score u of tilted mass at least m^(-4) on a set where no path reaches beyond W m has a displacement
x with the tests that the list asks for. -/
theorem entry_tests {Θ : ℝ} (hΘ : 0 ≤ Θ) {W : ℕ} (hW : 1 ≤ W) :
    ∃ c H : ℝ, 0 < c ∧ (W:ℝ) ≤ H ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ)
      (θ : ℝ) (u : ℤ) (E : Set S), 1 ≤ m → 0 ≤ θ → θ ≤ Θ → |(u:ℝ)| ≤ W * m → MeasurableSet E →
      (∀ᵐ ω ∂X.law, ω ∈ E → ⌊X.score 0 m 0 0 ω⌋ = u ∧ ω ∉ farPath X m (W * m)) →
      (m:ℝ)^(-4:ℝ) ≤ (X.law.tilted fun ω => θ * X.score 0 m 0 0 ω).real E →
      ∃ x : ℤ, |(x:ℝ)| ≤ H * m ∧ ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ (s : Time) (y : ℤ),
        ∃ F : Set (closeSites y (H * m) → Time → ℕ × ℝ), MeasurableSet F ∧
          c * (m:ℝ)^(-5:ℝ) * tiltMean X θ m * Real.exp (-(θ * u)) ≤
            (fieldLaw X).real {p | fieldBox y (H * m) s m p ∈ F} ∧
          EveryField X fun p => fieldBox y (H * m) s m p ∈ F → ∃ (l : List ℤ) (q : ℝ),
            NoiseRoute X.d p.1 p.2 s true (s + m) y l (y + e * x) q ∧
              (u:ℝ) ≤ q ∧ q < u + 1 := by
  have W1 : (1:ℝ) ≤ W := by exact_mod_cast hW
  let K : ℝ := Θ * W + Θ + 5 + 6 * W
  let D : ℕ := ⌈K + 12⌉₊
  have hD : K + 12 ≤ D := Nat.le_ceil _
  have WD : (W:ℝ) ≤ D := by nlinarith
  refine ⟨Real.exp (-Θ) / (6 * W),D,by positivity,WD,
    fun S _ X m θ u E hm hθ hθ' hu mE hE mass => ?_⟩
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have e5 : (m:ℝ)^(-5:ℝ) = ((m:ℝ)^5)⁻¹ := by rw [Real.rpow_neg m0.le]; norm_cast
  have e4 : (m:ℝ)^(-4:ℝ) = ((m:ℝ)^4)⁻¹ := by rw [Real.rpow_neg m0.le]; norm_cast
  let Z := tiltMean X θ m
  have Z1 : 1 ≤ Z := tilt_one X hθ
  obtain ⟨x,hx,site⟩ := best_site X (L := W * m) m0.le hθ mE (by push_cast; exact hE) mass
  push_cast at hx site
  let π := X.law.real (scoreAt X 0 m x 0 u)
  change (m:ℝ)^(-4:ℝ) * Z * _ ≤ _ * π at site
  let p₀ := Real.exp (-Θ) / (6 * W) * (m:ℝ)^(-5:ℝ) * Z * Real.exp (-(θ * u))
  have big : 2 * p₀ ≤ π := by
    have a : (m:ℝ)^(-4:ℝ) * Z * (Real.exp (-(θ * u)) * Real.exp (-Θ)) ≤ 3 * W * m * π := by
      refine le_trans ?_ (site.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
      · rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      · nlinarith [mul_le_mul W1 m1 zero_le_one (by linarith : (0:ℝ) ≤ W)]
    have b : 2 * p₀ = (m:ℝ)^(-4:ℝ) * Z * (Real.exp (-(θ * u)) * Real.exp (-Θ)) / (3 * W * m) := by
      simp only [p₀]
      rw [e4, e5]
      field_simp
      ring
    rw [b, div_le_iff₀ (by positivity), mul_comm π]
    exact a
  have small : Real.exp (-(m * K)) ≤ p₀ := by
    have a1 : (m:ℝ)^5 ≤ Real.exp (5 * m) := by
      rw [show 5 * (m:ℝ) = ((5:ℕ):ℝ) * m by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ m0.le (by linarith [Real.add_one_le_exp (m:ℝ)]) 5
    have a2 : 6 * (W:ℝ) ≤ Real.exp (6 * W * m) := by
      nlinarith [Real.add_one_le_exp (6 * W * (m:ℝ))]
    have a3 : Real.exp (-(θ * u)) ≥ Real.exp (-(Θ * W * m)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      calc θ * u ≤ θ * (W * m) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) hθ
        _ ≤ Θ * (W * m) := mul_le_mul_of_nonneg_right hθ' (by positivity)
        _ = _ := by ring
    have a4 : Real.exp (-Θ) ≥ Real.exp (-(Θ * m)) :=
      Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right hΘ m1))
    have i1 : Real.exp (-(5 * m)) ≤ (m:ℝ)^(-5:ℝ) := by
      rw [Real.exp_neg, e5]; exact inv_anti₀ (by positivity) a1
    have i2 : Real.exp (-(6 * W * m)) ≤ (6 * (W:ℝ))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) a2
    calc Real.exp (-(m * K)) = Real.exp (-(Θ * m)) * Real.exp (-(6 * W * m)) *
          Real.exp (-(5 * m)) * 1 * Real.exp (-(Θ * W * m)) := by
          rw [mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; simp only [K]; ring
      _ ≤ Real.exp (-Θ) * (6 * (W:ℝ))⁻¹ * (m:ℝ)^(-5:ℝ) * Z * Real.exp (-(θ * u)) := by gcongr
      _ = p₀ := by simp only [p₀, div_eq_mul_inv]
  refine ⟨x,hx.trans (mul_le_mul_of_nonneg_right WD m0.le),fun e he s y => ?_⟩
  obtain ⟨F,mF,le,path⟩ := one_test X hm hD le_rfl x u he s y
  refine ⟨F,mF,?_,path⟩
  change p₀ ≤ _
  change π - _ ≤ _ at le
  linarith

end TetrominoDeposition.Mix
