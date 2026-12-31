/-
Le Chen. T:sh-order, I10f. Counting the successful panels. Adapted from Shells.GainBins
and GainPeak. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightRepeatProofSampling
public import TetrominoDeposition.Sh.UprightTiltedProofTest
public import TetrominoDeposition.Shells.GainBins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Diameter (Region ClockLaw)
open Common (idx idx_mem site_bounds)
open Free (bin)
open GainBins (bins_apart moment)
open Repetition (joined_read)

variable {S : Scales} {s r v a : ℝ} {X : AxisZ}

def Bins {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∃ τ C t₁ : ℝ, 0 < τ ∧ 0 < C ∧ S.t₀ ≤ t₁ ∧ TiltedPanel.BinsWith τ C t₁ P f S v

theorem joined_local {a s : ℝ} {A B J : Set ℤ} {D : Region} (h1 : D.lo ≤ a) (h2 : a+s ≤ D.hi)
    (h3 : J ⊆ D.sites) {E : Set AxisZ} (hE : Reads (Repetition.JoinedIn v a s r A B J) E) :
    D.Local (fun X => X ∈ E) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → Repetition.JoinedIn v a s r A B J X → Repetition.JoinedIn v a s r A B J Y := by
    rintro X Y he ⟨p,hp,h4,h5,hc,h6⟩
    refine ⟨p,Interior.cyl_persist hp hc fun t ht z hz => ?_,h4,h5,hc,h6⟩
    exact he t ⟨h1.trans ht.1,ht.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hE.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hE.2 Y hY).symm))
  exact fun t ht z hz => (he t ht z hz).symm

/-- N consecutive pieces from y with total cost at most N b(s), at least half of
them with largest subcost at most r. -/
def Good (S : Scales) (v a s r : ℝ) (y : ℤ) (N : ℕ) (X : AxisZ) : Prop :=
  ∃ (q : ℕ → History) (x : ℕ → ℤ), x 0 = y ∧
    (∀ j < N, Diameter.panel (a+j*s) s X (q j) ∧ (q j).start = x j ∧ (q j).finish = x (j+1)) ∧
    ∑ j ∈ Finset.range N, cost v (q j) ≤ N * S.B s ∧
    ∃ G ⊆ Finset.range N, (N:ℝ) ≤ 2*G.card ∧ ∀ j ∈ G, BarrierAtMost v r (q j)

/-- The event that two bins are joined in the j-th interval. -/
def hit (S : Scales) (v a s r : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ) : Set AxisZ :=
  (joined_read v (a+j*s) s r (bin S s y i) (bin S s y i') univ).choose

lemma hit_reads (S : Scales) (v a s r : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ) :
    Reads (Repetition.JoinedIn v (a+j*s) s r (bin S s y i) (bin S s y i') univ) (hit S v a s r y j i i') :=
  (joined_read v (a+j*s) s r (bin S s y i) (bin S s y i') univ).choose_spec

/-- If every pair of bins is joined with a small probability, then a path with
many successful intervals is unlikely. The bound p₀ is independent of r. -/
theorem rare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (law : ClockLaw (P.map f)) {vel : ℝ → ℝ} (hS : S.Physical vel) (hB : Forcing.Bins P f S v) :
    ∃ p₀ s₁ : ℝ, 0 < p₀ ∧ S.t₀ ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ (N : ℕ), 1 ≤ N → ∀ (a r : ℝ) (y : ℤ),
      (∀ (j : ℕ) (i i' : ℤ), (P.map f).real (hit S v a s r y j i i') ≤ p₀) →
        P.real {w | Good S v a s r y N (f w)} ≤ Real.exp (-1) := by
  classical
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hZ⟩ := hB
  obtain ⟨K,hK,hunion⟩ := Common.penalized_union hτ (show 0 < 2*C+3 by positivity) 0
  let Λ := 2*K+1
  obtain ⟨s₂,hs₂⟩ := eventually_atTop.mp (hS.grow.eventually_ge_atTop 1)
  refine ⟨Real.exp (-(2*τ*Λ)),max t₁ s₂,Real.exp_pos _,ht₁.trans (le_max_left _ _),?_⟩
  intro s hs N hN a r y hp
  have hst : t₁ ≤ s := (le_max_left _ _).trans hs
  have hB1 : 1 ≤ S.B s := hs₂ s ((le_max_right _ _).trans hs)
  have hW : 1 ≤ S.W s := one_le_pow₀ hB1
  have hs0 : 0 < s := hS.t₀_pos.trans_le (ht₁.trans hst)
  choose Z mZ lZ iZ cZ bZ using fun (j : ℕ) (i : ℤ) => hZ s hst (a+j*s) (y+i*⌈S.W s⌉:ℤ)
  let V : ℕ → ℤ → ℤ → AxisZ → ℝ := fun j i i' X =>
    Z j i X/4 + (hit S v a s r y j i i').indicator (fun _ => Λ) X
  let b (d : Fin N → ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, if h : j < N then d ⟨j,h⟩ else 0
  let E (d : Fin N → ℤ) := {X | K*N + (1/8)*∑ j, |(d j:ℝ)| <
    ∑ j : Fin N, V j (b d j) (b d (j.val+1)) X}
  have hE (d) : (P.map f).real (E d) ≤ ∏ j, Diameter.binWeight τ (2*C+3) K (d j) := by
    refine Diameter.bin_chernoff hτ d (Common.consecutive (u := a) law hs0 ?_ ?_) ?_
    · intro j
      exact ((mZ _ _).div_const 4).add (measurable_const.indicator (hit_reads _ _ _ _ _ _ _ _ _).1)
    · intro j X Y hX hY he
      have h1 := lZ j (b d j) X Y hX hY he
      have h2 := joined_local (D := ⟨a+(j:ℕ)*s,a+(j:ℕ)*s+s,univ⟩) le_rfl le_rfl subset_rfl
        (hit_reads S v a s r y j (b d j) (b d (j.val+1))) X Y hX hY he
      simp only [V,h1,indicator,eq_iff_iff.mp h2]
    · intro j
      exact moment (mZ _ _) (iZ _ _) (cZ _ _) (hit_reads _ _ _ _ _ _ _ _ _).1 (hp _ _ _)
  have hU : P.real (f ⁻¹' ⋃ d, E d) ≤ Real.exp (-1) := by
    have h1 := hunion N E hE
    have mE : ∀ d, MeasurableSet (E d) := fun d => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ =>
        ((mZ _ _).div_const 4).add (measurable_const.indicator (hit_reads _ _ _ _ _ _ _ _ _).1))
    rw [measureReal_def,Measure.map_apply mf (.iUnion mE)] at h1
    refine h1.trans ?_
    rw [neg_zero,zero_mul,Real.exp_zero,one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hN))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hU
  filter_upwards [reg,ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => bZ j i] with w hw hbd hx
  obtain ⟨q,x,hx0,hq,hsum,G,hG,hcard,hpeak⟩ := hx
  let i : ℕ → ℤ := fun j => idx S s y (x j)
  have hi0 : i 0 = 0 := by simp [i,idx,hx0]
  let d (j : Fin N) := i (j.val+1) - i j
  have hb (n : ℕ) (hn : n ≤ N) : b d n = i n := by
    unfold b
    rw [Finset.sum_congr (g := fun j => i (j+1)-i j) rfl (fun j hj =>
      dite_eq_left ((Finset.mem_range.mp hj).trans_le hn)),Finset.sum_range_sub,hi0,sub_zero]
  refine mem_iUnion.mpr ⟨d,?_⟩
  change K*N + (1/8)*∑ j, |(d j:ℝ)| < ∑ j : Fin N, V j (b d j) (b d (j.val+1)) (f w)
  have e1 : ∑ j : Fin N, V j (b d j) (b d (j.val+1)) (f w) =
      ∑ j ∈ Finset.range N, V j (i j) (i (j+1)) (f w) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => V j (i j) (i (j+1)) (f w))]
    exact Finset.sum_congr rfl fun j _ => by rw [hb _ j.isLt.le,hb _ j.isLt]
  have e2 : ∑ j, |(d j:ℝ)| = ∑ j ∈ Finset.range N, |((i (j+1)-i j:ℤ):ℝ)| :=
    Fin.sum_univ_eq_sum_range (fun j => |((i (j+1)-i j:ℤ):ℝ)|) N
  rw [e1,e2]
  have hBs : 0 < S.B s := zero_lt_one.trans_le hB1
  have hWs : 0 < S.W s := zero_lt_one.trans_le hW
  -- the displacements
  have h1 : ∑ j ∈ Finset.range N, |((i (j+1)-i j:ℤ):ℝ)| ≤
      ∑ j ∈ Finset.range N, (2*Z j (i j) (f w) + 2*(cost v (q j)/S.B s) + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hq1,hq2,hq3⟩ := hq j (Finset.mem_range.mp hj)
    have m1 : x j ∈ bin S s y (i j) := idx_mem hW y (x j)
    have m2 : x (j+1) ∈ bin S s y (i (j+1)) := idx_mem hW y (x (j+1))
    have h2 := (hbd j (i j)).2 (q j) hq1 (by
      rw [hq2]
      obtain ⟨h3,h4⟩ := m1
      constructor
      · exact_mod_cast h3
      · have h5 : x j ≤ y+i j*⌈S.W s⌉+⌈S.W s⌉-1 := by
          have : (i j+1)*⌈S.W s⌉ = i j*⌈S.W s⌉+⌈S.W s⌉ := by ring
          omega
        have h6 : (x j:ℝ) ≤ ((y+i j*⌈S.W s⌉:ℤ):ℝ)+⌈S.W s⌉-1 := by exact_mod_cast h5
        linarith [Int.ceil_lt_add_one (S.W s)])
    have h3 := bins_apart hW m1 m2
    have h4 : |((q j).displacement:ℝ)|/(2*S.W s) = |(x (j+1):ℝ)-x j|/S.W s/2 := by
      rw [History.displacement,hq2,hq3,Int.cast_sub,div_div,mul_comm (2:ℝ)]
    rw [h4] at h2
    linarith
  have h2 : ∑ j ∈ Finset.range N, cost v (q j)/S.B s ≤ N := by
    rw [← Finset.sum_div,div_le_iff₀ hBs]; exact hsum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h1
  -- the charges
  have h3 : ∑ j ∈ Finset.range N, V j (i j) (i (j+1)) (f w) =
      (∑ j ∈ Finset.range N, Z j (i j) (f w))/4 + ∑ j ∈ Finset.range N,
        (hit S v a s r y j (i j) (i (j+1))).indicator (fun _ => Λ) (f w) := by
    rw [Finset.sum_div,← Finset.sum_add_distrib]
  have hΛ : 0 < Λ := by simp only [Λ]; positivity
  have h4 : (G.card:ℝ)*Λ ≤ ∑ j ∈ Finset.range N,
      (hit S v a s r y j (i j) (i (j+1))).indicator (fun _ => Λ) (f w) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG
      fun j _ _ => indicator_nonneg (fun _ _ => hΛ.le) _)
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    obtain ⟨hq1,hq2,hq3⟩ := hq j (Finset.mem_range.mp (hG hj))
    have : f w ∈ hit S v a s r y j (i j) (i (j+1)) := ((hit_reads _ _ _ _ _ _ _ _ _).2 _ hw).mpr
      ⟨q j,hq1,hq2 ▸ idx_mem hW y (x j),hq3 ▸ idx_mem hW y (x (j+1)),
        fun _ _ => mem_univ _,hpeak j hj⟩
    rw [indicator_of_mem this]
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h5 : (N:ℝ)*Λ ≤ 2*(G.card*Λ) := by
    calc _ ≤ 2*G.card*Λ := mul_le_mul_of_nonneg_right hcard hΛ.le
      _ = _ := by ring
  have h6 : (N:ℝ)*Λ = 2*(K*N)+N := by simp only [Λ]; ring
  rw [h3]
  linarith

end TetrominoDeposition.Sh.Upright.Forcing
