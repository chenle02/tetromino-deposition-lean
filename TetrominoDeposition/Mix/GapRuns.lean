/-
Le Chen. Along the hitting times the slope is halved after a number of
steps that does not depend on the diagram, and the resulting gap for one record of constants.
The library assumes long runs in one diagram; here a run of each length may come from another
diagram. Book, Chapter 14, L:power-gap-lower.
-/
module

public import TetrominoDeposition.Mix.GapFamilyEnd
public import TetrominoDeposition.Mix.GapTarget
public import TetrominoDeposition.Ages.GapHitPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Ages Ages.Diagram Graphical

universe v

variable {cap : ℝ}

namespace GapNumbers

/-- A run whose length depends only on the numbers contains a level at which the energy is
nearly constant over J scales. -/
lemma pick_profile (p : GapNumbers cap) (J : ℕ) {δ : ℝ} (hd : 0 < δ) (P : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {ν : Measure (Profile ℝ)}, p.Holds X ν → ∀ T : ℕ → ℝ, X.HitList cap T → ∀ i : ℕ,
      X.slope 0 (1/8) cap (T i)/2 < X.slope 0 (1/8) cap (T (i+R)) →
      ∃ (j n : ℕ) (b : ℝ), P ≤ j ∧ 0 < b ∧ b ≤ X.slope 0 (1/8) cap (T j) ∧
        X.slope 0 (1/8) cap (T j) ≤ 2*b ∧ (2:ℝ)^n ≤ X.width 0 (1/8) cap (T j) ∧
        X.width 0 (1/8) cap (T j) < 2*(2:ℝ)^n ∧ J ≤ n ∧
        (∀ x : ℤ, (∫ P, |P x| ∂ν) ≤
          (1+2*p.D)*b*(δ*X.width 0 (1/8) cap (T j)+|(x:ℝ)|)) ∧
        gapEnergy ν b (n-J) ≤ 4*(1+2*p.D)+2 ∧
        gapEnergy ν b (n-J)-gapEnergy ν b (n+1) ≤ δ := by
  have hD := p.hD
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+4*p.D)/δ)
  have hbound := (div_lt_iff₀ hd).mp hm
  have hm' : 1 ≤ m := by
    by_contra! hn
    have he : m = 0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hbound
    linarith only [hbound,hD]
  obtain ⟨N,hN,hpow⟩ := ((eventually_ge_atTop (J+1+P)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (1/δ)))).exists
  refine ⟨m*N,Nat.mul_pos hm' (by omega),?_⟩
  intro Ω _ X ν hX T ht i hi
  let G := hX.setup
  obtain ⟨f,hf,hf',hstep⟩ := ht.dyadic G
  let b := X.slope 0 (1/8) cap (T i)/2
  have hb : 0 < b := half_pos (G.H_pos (ht.one i))
  have he : X.slope 0 (1/8) cap (T i) = 2*b := (mul_div_cancel₀ _ two_ne_zero).symm
  have hw : X.width 0 (1/8) cap (T i) ≤ (2:ℝ)^(f i+1) := by rw [pow_succ']; exact (hf' i).le
  have h₀ : gapEnergy ν b (f i+1) ≤ 1+4*p.D := G.energy_at (ht.one i) hw hb he.le
  have ha := gap_energy_anti G.limit G.inv b
  obtain ⟨j,hj,hj',hn,hn',hd'⟩ := gap_index f hstep ha (gap_energy_nonneg ν b)
    (show J+1 ≤ N by omega) (h₀.trans_lt hbound)
  have hu : X.slope 0 (1/8) cap (T j) ≤ 2*b := (ht.anti (show i ≤ j by omega)).trans_eq he
  have hg := (ha hn').trans h₀
  refine ⟨j,f j,b,by omega,hb,hi.le.trans (ht.anti hj'),hu,hf j,hf' j,hn,?_,
    by linarith only [hg,hD],hd'⟩
  have hp : 1 ≤ δ*2^(j-i) := (div_le_iff₀' hd).mp
    (hpow.trans (pow_le_pow_right₀ one_le_two (show N ≤ j-i by omega)))
  have hg' := ht.grow i (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at hg'
  have hB : X.envelope 0 (1/8) (T i) ≤ δ*X.envelope 0 (1/8) (T j) :=
    (le_mul_of_one_le_left (G.B_pos (ht.one i)).le hp).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hg' hd.le))
  intro x
  have hh : (∫ P, |P x| ∂ν) ≤
      p.D*(X.envelope 0 (1/8) (T i)+|(x:ℝ)| * X.slope 0 (1/8) cap (T i)) :=
    ((G.stat.2 ν G.limit).2 (T i) (ht.one i)).1 x
  rw [he] at hh
  rw [← G.WH (ht.one j)] at hB
  have hw₀ := G.W_pos (ht.one j)
  have h₁ := hB.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu hw₀.le) hd.le)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hD.le,
    mul_nonneg hb.le (abs_nonneg (x:ℝ)),mul_pos hb (mul_pos hd hw₀)]

/-- The hitting times grow at a rate given by the numbers. -/
lemma record_lower (p : GapNumbers cap) {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ν : Measure (Profile ℝ)} (hX : p.Holds X ν) {T : ℕ → ℝ} (ht : X.HitList cap T) (i : ℕ) :
    (2:ℝ)^i/(1+p.C) ≤ T i := by
  let G := hX.setup
  have hb : (2:ℝ)^i ≤ X.envelope 0 (1/8) (T i) := by
    have hg := ht.grow 0 i
    rw [Nat.zero_add] at hg
    exact (le_mul_of_one_le_right (by positivity) (G.B_one (ht.one 0))).trans hg
  have hC : 0 < 1+p.C := add_pos one_pos p.hC
  have ha := ht.one i
  have hs : Real.sqrt (T i) ≤ T i := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ha,
    by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans ha) ha⟩
  refine (div_le_iff₀' hC).mpr ?_
  exact (hb.trans (envelope_upper G.scores G.zero_band ha (by norm_num))).trans
    (mul_le_mul_of_nonneg_left hs hC.le)

/-- One number of steps halves the slope along the hitting times of every diagram. -/
lemma halve (p : GapNumbers cap) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω)
      (ν : Measure (Profile ℝ)), p.Holds X ν → ∀ T : ℕ → ℝ, X.HitList cap T → ∀ i : ℕ,
        X.slope 0 (1/8) cap (T (i+N)) ≤ X.slope 0 (1/8) cap (T i)/2 := by
  by_contra! hlong
  have hD := p.hD
  have hp (A : ℝ) (hA : 1 ≤ A) (ε : ℝ) (he : 0 < ε) (P : ℕ) :
      ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω) (ν : Measure (Profile ℝ))
        (_ : p.Holds X ν) (T : ℕ → ℝ) (_ : X.HitList cap T) (j n : ℕ),
        P ≤ j ∧ (2:ℝ)^n ≤ X.width 0 (1/8) cap (T j) ∧
        X.width 0 (1/8) cap (T j) < 2*(2:ℝ)^n ∧
        ∀ i : ℤ, |(i:ℝ)| ≤ A*X.width 0 (1/8) cap (T j) →
          let h := X.slope 0 (1/8) cap (T j)
          ν.real {P | ε*X.envelope 0 (1/8) (T j) < |P i-gapSlope h n P*i*h|} ≤ ε := by
    obtain ⟨J,δ,hd,hm⟩ := gap_mesh.{v} (by positivity : 0 < 1+2*p.D) hA he
    obtain ⟨R,hR,hpick⟩ := pick_profile.{v} p J hd P
    obtain ⟨Ω,mΩ,X,ν,hX,T,ht,i,hi⟩ := hlong R hR
    obtain ⟨j,n,b,hj,hb,h₁,h₂,hw,hu,hn,hq,he',hd'⟩ := hpick hX T ht i hi
    refine ⟨Ω,mΩ,X,ν,hX,T,ht,j,n,hj,hw,hu,?_⟩
    have ha := hm hX.limit hX.inv hb h₁ h₂ hw hu hn hq he' hd'
    rw [hX.setup.WH (ht.one j)] at ha
    exact ha
  choose Ω mΩ X ν hX T ht j n hj hl hu he using fun m : ℕ =>
    hp ((m:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg m)) (1/((m:ℝ)+1)) (by positivity) m
  have hlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hgrow : Tendsto (fun m => T m (j m)) atTop atTop :=
    tendsto_atTop_mono (fun m => p.record_lower (hX m) (ht m) (j m))
      (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).atTop_div_const
        (add_pos one_pos p.hC)).comp hlim)
  let Y : GapFamily.{v} cap := ⟨p,Ω,mΩ,X,ν,hX,fun m => T m (j m),n,fun m => (ht m).one _,
    hgrow,fun m => (ht m).record _,hl,hu,by
      intro A _ ε hε
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (max A (1/ε)))] with m hm
      obtain ⟨ha,hb⟩ := max_le_iff.mp hm
      have h₁ : A ≤ (m:ℝ)+1 := ha.trans (le_add_of_nonneg_right zero_le_one)
      have h₂ : 1/((m:ℝ)+1) ≤ ε :=
        (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hε).mp
          (hb.trans (le_add_of_nonneg_right zero_le_one)))
      have hν := (hX m).limit.1
      intro t h i hi
      have hi' := hi.trans (mul_le_mul_of_nonneg_right h₁
        ((hX m).setup.W_pos ((ht m).one _)).le)
      refine le_trans ?_ ((he m i hi').trans h₂)
      exact measureReal_mono fun _ hz => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right h₂ ((hX m).setup.B_pos ((ht m).one _)).le) hz⟩
  exact Y.impossible

/-- The gap with constants that depend only on the numbers and on the initial growth. -/
theorem speed_gap (p : GapNumbers cap) {c t₀ : ℝ} (hc : 0 < c) (ht : 1 ≤ t₀) :
    ∃ ξ q d D : ℝ, 0 < ξ ∧ 1 < q ∧ 0 < d ∧ 0 < D ∧
      ∀ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω) (ν : Measure (Profile ℝ)),
        p.Holds X ν → X.InitialGrowth c t₀ → X.SpeedGap cap ξ q d D := by
  let R := max 2 (p.L*p.A+1)
  have hR : 2 ≤ R := le_max_left _ _
  have hr : p.L*p.A < R := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨M,hM,hits⟩ := gap_hits.{v} p.hC hc ht p.hL p.hA (one_lt_two.trans_le hR)
    hr p.a p.c cap p.ζ p.b p.ha
  obtain ⟨N,hN,hhalf⟩ := halve.{v} p
  obtain ⟨ξ,q,d,D,hξ,hq,hd,hD,hpow⟩ := gap_power.{v} p.hA p.hL p.hcap hM hN
    p.a p.c p.C p.γ p.M p.ζ p.b p.ha
  refine ⟨ξ,q,d,D,hξ,hq,hd,hD,?_⟩
  intro Ω _ X ν hX hg
  obtain ⟨T,hT⟩ := hits hX.scores hg hX.ratios p.hζ
  have hl : X.HitList cap T := by
    refine ⟨fun i => (hT i).1,fun i => (hT i).2.2.2.1,?_,antitone_nat_of_succ_le ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right hR (hX.setup.B_pos (hT i).1).le).trans
        (hT i).2.2.2.2.1
    · intro i
      have hi := (hT i).1
      have hs := (hT i).2.2.1
      have hle := (le_mul_of_one_le_left (zero_le_one.trans hi) p.hA.le).trans hs
      exact (hX.ratios (T i) hi (T (i+1)) hle).2.2.2.2.2
        ((le_div_iff₀ (zero_lt_one.trans_le hi)).mpr hs)
  exact hpow hX.scores hX.speed hX.ratios T
    (fun i => ⟨(hT i).1,(hT i).2.1,(hT i).2.2.1⟩) (hhalf Ω _ X ν hX T hl)

end GapNumbers

/-- The hypothesis left for `UniformGap`: one record of constants for all fractions 0 < α ≤ 1.
It collects the inputs of `Ages.Diagram.speed_gap`, with every constant before the fraction. -/
def UniformGapInput.{w} : Prop :=
  ∃ (cap : ℝ) (p : GapNumbers cap) (c t₀ : ℝ), 0 < c ∧ 1 ≤ t₀ ∧
    ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S),
      (∃ ν : Measure (Profile ℝ), p.Holds X ν) ∧ X.InitialGrowth c t₀

theorem uniformGap_of (h : UniformGapInput.{v}) : UniformGap.{v} := by
  obtain ⟨cap,p,c,t₀,hc,ht,hX⟩ := h
  obtain ⟨ξ,q,d,D,hξ,hq,hd,hD,hgap⟩ := GapNumbers.speed_gap.{v} p hc ht
  refine ⟨cap,ξ,q,d,D,p.hcap.1,p.hcap.2,hξ,hq,hd,hD,?_⟩
  intro S _ X
  obtain ⟨⟨ν,hν⟩,hg⟩ := hX S X
  exact hgap S _ X ν hν hg

end TetrominoDeposition.Mix
