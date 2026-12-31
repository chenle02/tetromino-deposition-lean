/-
Le Chen. L:mix-a52 with constants common to all fractions, unit C10 of plan (c). The records,
the range and cost of a path, and the count of tests. Ported from `Shells/Diameter` (the
modules `Intervals`, `Panels`, `Data`, `Association`, `Tally*` and `Joint`) with the units of
space and of cost apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Spread.Power
public import TetrominoDeposition.Shells.Diameter.Tally
public import TetrominoDeposition.Shells.Diameter.Association
public import TetrominoDeposition.Shells.Diameter.Joint
public import TetrominoDeposition.Shells.Diameter.InsertGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Cell (AxisZ)
open Shells Shells.Diameter
open Shells.Variables (Scales)

universe u

section

/-- All subintervals of the tested path, including either layer
of any internal launch. The range uses every pair of layers. -/
def RangeCost (S : Spans) (v s L : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h →
      |(p.restrict a b).cost v| ≤ L*S.B h ∧
      ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
        |(p.site c : ℝ) - p.site d| ≤ L*S.W h

end

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every pair in the inner band must connect within the outer one. -/
def Gain (S : Spans) (v a t z A H D : ℝ) (X : AxisZ) : Prop :=
  ∀ i ∈ siteWindow z (A*S.W t), ∀ y ∈ siteWindow z (A*S.W t),
    ∃ p : History, panel a t X p ∧ p.start = i ∧ p.finish = y ∧
      p.Confined none (siteWindow z (D*S.W t)) ∧ p.cost v ≤ -(H*S.B t)

end

/-- A probability space of records of the film, with the units of one diagram and its speed v. The
estimates on it are hypotheses of the lemmas that use them. -/
structure Data (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  v : ℝ
  S : Spans
  good : S.Good
  clocks : ClockLaw (law.map read)
  support : ∀ᵐ ω ∂law, RegularAxis (read ω) ∧ FiniteSearch (read ω)
  cut : ∀ X, RegularAxis X → Cutting X

namespace Data

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)

attribute [instance] prob

abbrev μ := D.law.map D.read
abbrev B : ℝ → ℝ := D.S.B
abbrev W : ℝ → ℝ := D.S.W

instance : IsProbabilityMeasure D.μ :=
  (Measure.isProbabilityMeasure_map_iff D.meas.aemeasurable).mpr inferInstance

lemma transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.μ.real E = D.law.real {ω | D.read ω ∈ E} :=
  congrArg ENNReal.toReal (Measure.map_apply D.meas h)

end Data

section

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {E V Y : Set AxisZ} {R : Region} {p : ℝ}

/-- Apply association before any selection of paths or panels.
The indicator of the union is increasing in the test rectangle.
On a successful test it agrees with the indicator of the lead. -/
lemma Data.ramp (hr : R.lo < R.hi) (hf : R.sites.Finite)
    (he : MeasurableSet E) (hy : MeasurableSet Y) (hv : MeasurableSet V)
    (hl : R.Local (fun X => X ∈ E)) (hi : R.Increasing E)
    (hu : R.Increasing (Y ∪ V)) (hp : p ≤ D.μ.real E)
    (h : ∀ X, RegularAxis X → X ∈ E → X ∈ V → X ∈ Y) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  have ha := D.clocks.association R hr hf E (Y ∪ V) he (hy.union hv) hl hi hu
  have heq : D.μ.real (E ∩ (Y ∪ V)) = D.μ.real (E ∩ Y) := by
    rw [D.transport (he.inter (hy.union hv)),D.transport (he.inter hy)]
    apply measureReal_congr
    filter_upwards [D.support] with ω hω
    constructor
    · rintro ⟨he',hy'|hv'⟩
      · exact ⟨he',hy'⟩
      · exact ⟨he',h _ hω.1 he' hv'⟩
    · exact fun ⟨e,y⟩ => ⟨e,.inl y⟩
  have hu' : D.μ.real (Y ∪ V) = D.μ.real Y + D.μ.real (V \ Y) := by
    rw [show Y ∪ V = Y ∪ (V \ Y) by ext; simp]
    exact measureReal_union (Set.disjoint_left.mpr fun _ hy' h => h.2 hy') (hv.diff hy)
  rw [heq,hu',mul_add] at ha
  exact (mul_le_mul_of_nonneg_right hp measureReal_nonneg).trans
    (le_sub_iff_add_le'.mpr ha)

end

section

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

variable {ι : Type} (I : Finset ι) (E : ι → Set AxisZ)

lemma Data.tally_expect (D : Data Ω) (he : ∀ i ∈ I, MeasurableSet (E i)) :
    Integrable (fun ω => tallyCount I E (D.read ω)) D.law ∧
    (∫ ω, tallyCount I E (D.read ω) ∂D.law) = ∑ i ∈ I, D.μ.real (E i) := by
  have hi (i) (h : i ∈ I) : Integrable
      (fun ω => (E i).indicator (fun _ => (1:ℝ)) (D.read ω)) D.law :=
    (integrable_const (1:ℝ)).indicator (D.meas (he i h))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold tallyCount
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [D.transport (he i h)]
  exact integral_indicator_one (D.meas (he i h))

end

section

open scoped Classical

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma tally_upper (J : Finset ℤ) (Y : ℤ → Set AxisZ) (B : Set Ω)
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hu : ∀ᵐ ω ∂D.law, ω ∉ B → ∃ L : Finset ℤ,
      L.card ≤ 10 ∧ ∀ j ∈ J, D.read ω ∈ Y j → j ∈ L) :
    (∑ j ∈ J, D.μ.real (Y j)) ≤ 10 + (J.card : ℝ) * D.law.real B := by
  obtain ⟨hi,he⟩ := D.tally_expect J Y hY
  have hall (ω) : tallyCount J Y (D.read ω) ≤ (J.card : ℝ) := by
    rw [tallyCount_eq]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have h : ∀ᵐ ω ∂D.law, ω ∉ B → tallyCount J Y (D.read ω) ≤ 10 := by
    filter_upwards [hu] with ω hω hb
    obtain ⟨L,hn,hL⟩ := hω hb
    have hs : (J.filter fun j => D.read ω ∈ Y j) ⊆ L :=
      fun j hj => hL j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    rw [tallyCount_eq]
    exact_mod_cast (Finset.card_le_card hs).trans hn
  have hb := tally_cap univ B (by norm_num : (0:ℝ) ≤ 10) (Nat.cast_nonneg _) hi hall h
  rwa [setIntegral_univ,probReal_univ,mul_one,he] at hb

lemma tally_lower (I : Finset (ℕ × ℤ)) (J : Finset ℤ)
    (Y : ℤ → Set AxisZ) (V : ℤ → ℕ × ℤ → Set AxisZ) (A B : Set Ω) {m : ℕ}
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hV : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (V j i))
    (hl : ∀ᵐ ω ∂D.law, ω ∉ B → ω ∈ A → ∃ j ∈ J, D.read ω ∉ Y j ∧
      ∃ L : Finset (ℕ × ℤ), L ⊆ I ∧ m ≤ 2*L.card ∧ ∀ i ∈ L, D.read ω ∈ V j i) :
    (m:ℝ)/2 * (D.law.real A - D.law.real B) ≤
      ∑ j ∈ J, ∑ i ∈ I, D.μ.real (V j i \ Y j) := by
  let W j i := V j i \ Y j
  let f j ω := tallyCount I (W j) (D.read ω)
  let g ω := ∑ j ∈ J, f j ω
  have hf (j) (hj : j ∈ J) := D.tally_expect I (W j)
    (fun i hi => (hV j hj i hi).diff (hY j hj))
  have hi (j) (hj : j ∈ J) : Integrable (f j) D.law := (hf j hj).1
  have hp (ω j) (_ : j ∈ J) : 0 ≤ f j ω := by
    unfold f
    rw [tallyCount_eq]
    exact Nat.cast_nonneg _
  have hmono : D.law.real (A \ B) ≤ D.law.real {ω | (m:ℝ)/2 ≤ g ω} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hl] with ω hω h
    obtain ⟨j,hj,hy,L,hL,hn,hw⟩ := hω h.2 h.1
    refine le_trans ?_ (Finset.single_le_sum (hp ω) hj)
    refine le_trans ?_ (tallyCount_ge I (W j) (D.read ω) hL (fun i hi => ⟨hw i hi,hy⟩))
    rw [div_le_iff₀ two_pos,mul_comm]
    exact_mod_cast hn
  have hn : 0 ≤ᵐ[D.law] g := Eventually.of_forall fun ω => Finset.sum_nonneg (hp ω)
  refine (mul_le_mul_of_nonneg_left
    ((le_measureReal_sdiff (measure_ne_top D.law _)).trans hmono)
    (div_nonneg (Nat.cast_nonneg m) zero_le_two)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) _).trans_eq ?_
  unfold g
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j hj => (hf j hj).2

end Data

end

section

open scoped Classical

namespace Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma tally (I : Finset (ℕ × ℤ)) (J : Finset ℤ) (Y : ℤ → Set AxisZ)
    (V E : ℤ → ℕ × ℤ → Set AxisZ) (A B : Set Ω) {m : ℕ} {p t δ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (ht : 0 < t)
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hV : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (V j i))
    (hE : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (E j i))
    (hramp : ∀ j ∈ J, ∀ i ∈ I, p * D.μ.real (V j i \ Y j) ≤
      D.μ.real (E j i ∩ Y j) - D.μ.real (E j i) * D.μ.real (Y j))
    (htail : ∀ j ∈ J, D.μ.real {X | t ≤ ∑ i ∈ I, centered D.μ (E j i) X} ≤ δ)
    (hupper : ∀ᵐ ω ∂D.law, ω ∉ B → ∃ L : Finset ℤ, L.card ≤ 10 ∧
      ∀ j ∈ J, D.read ω ∈ Y j → j ∈ L)
    (hlower : ∀ᵐ ω ∂D.law, ω ∉ B → ω ∈ A → ∃ j ∈ J, D.read ω ∉ Y j ∧
      ∃ L : Finset (ℕ × ℤ), L ⊆ I ∧ m ≤ 2*L.card ∧ ∀ i ∈ L, D.read ω ∈ V j i) :
    D.law.real A ≤ D.law.real B +
      (t * (10 + (J.card:ℝ) * D.law.real B) + (J.card:ℝ) * (I.card:ℝ) * δ) / (p*m/2) := by
  have hu := D.tally_upper J Y B hY hupper
  have hl := D.tally_lower I J Y V A B hY hV hlower
  have hg (j) (hj : j ∈ J) :=
    tally_gain I (Y j) (V j) (E j) ht (hE j hj) (hramp j hj) (htail j hj)
  have hm' : 0 < p*m/2 := div_pos (mul_pos hp (Nat.cast_pos.mpr hm)) two_pos
  rw [← sub_le_iff_le_add',le_div_iff₀' hm']
  calc
    _ = p * ((m:ℝ)/2 * (D.law.real A - D.law.real B)) := by ring
    _ ≤ p * (∑ j ∈ J, ∑ i ∈ I, D.μ.real (V j i \ Y j)) := mul_le_mul_of_nonneg_left hl hp.le
    _ ≤ ∑ j ∈ J, (t * D.μ.real (Y j) + I.card * δ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hg
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hu ht.le) le_rfl

end Data

end

section

variable {Z : Type} [MeasurableSpace Z] {c : ℝ} {E : Z → AxisZ → Prop}

namespace Data

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)

lemma uniform (he : Joint E) (hc : 0 ≤ c)
    (h : ∀ z, D.law.real {ω | E z (D.read ω)} ≤ c) : Uniform D.μ c E := by
  obtain ⟨A,hA,ha⟩ := he
  have hu (z : Z) : D.μ.real {X | (z,X) ∈ A} ≤ c := by
    have hm : MeasurableSet {X | (z,X) ∈ A} := hA.preimage measurable_prodMk_left
    rw [D.transport hm]
    refine le_trans ?_ (h z)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω
    exact (ha (D.read ω) hω.1 hω.2 z).mp
  exact ⟨A,hA,ha,hu,fun ν _ => joint_product hA hc hu ν⟩

end Data

end

section

variable {X Y : AxisZ} {S : Spans} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma bridge_leads (cut : Cutting X)
    (h : Bridge a T f U floor b u t (siteWindow z (A*S.W t)) (v*t+H*S.B t) X)
    (he : Gain S v u t z A H D X) :
    Leads a T f U floor b X := by
  obtain ⟨p,q,hp,hq,hi,hj,r,hf,hc⟩ := h
  obtain ⟨k,hk,hl,hr,_,hk'⟩ := he _ hi _ hj
  obtain ⟨w,hw,hs,he',hw'⟩ := splice_join cut hp hk hq hl.symm hr
  refine ⟨w,r+w.reward,⟨hw,r,by rwa [hs,he'],rfl⟩,hc.mono ?_⟩
  rw [History.cost,panel_duration_gain hk] at hk'
  rw [hw',Int.cast_add,Int.cast_add]
  linarith only [hk']

end

end TetrominoDeposition.Mix.Spread
