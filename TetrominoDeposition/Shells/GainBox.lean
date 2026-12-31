/-
Le Chen. If no connection gains, then no subpath in a box gains. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.GainSmall
public import TetrominoDeposition.Shells.GainRepeat

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.GainBox

open Cell (AxisZ)
open Diameter (panel)
open Variables (Scales)
open GainLinks GainLaw Interior

/-- Every path inside the middle half of the slab with ends near y costs at least -r. -/
def Low (S : Scales) (v r a T : ℝ) (y : ℤ) (A : ℝ) (X : AxisZ) : Prop :=
  ∀ p : History, p.Valid X none → a+T/4 ≤ time p.first → time p.last ≤ a+3*T/4 →
    |(p.start:ℝ)-y| ≤ A*S.W T → |(p.finish:ℝ)-y| ≤ A*S.W T → -r ≤ p.cost v

/-- The nearest site of a grid below. -/
lemma site_near {W R : ℝ} (hW : 1 ≤ W) {i y : ℤ} (h : |(i:ℝ)-y| ≤ R*W) :
    ∃ k : ℤ, |(k:ℝ)| ≤ R+1 ∧ |(i:ℝ)-(y+k*⌈W⌉:ℤ)| ≤ 2*W := by
  set m := ⌈W⌉ with hm
  have hm0 : 0 < m := Int.ceil_pos.mpr (zero_lt_one.trans_le hW)
  have h1 : W ≤ m := Int.le_ceil _
  have h2 : (m:ℝ) ≤ 2*W := by linarith [Int.ceil_lt_add_one W]
  have h3 : (((i-y)/m*m:ℤ):ℝ) ≤ ((i-y:ℤ):ℝ) := Int.cast_le.mpr (Int.ediv_mul_le _ hm0.ne')
  have h4 : ((i-y:ℤ):ℝ) < ((((i-y)/m+1)*m:ℤ):ℝ) :=
    Int.cast_lt.mpr (Int.lt_ediv_add_one_mul_self _ hm0)
  push_cast at h3 h4
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  refine ⟨(i-y)/m,?_,?_⟩
  · set k : ℝ := (((i-y)/m:ℤ):ℝ) with hk
    obtain ⟨h5,h6⟩ := abs_le.mp h
    have hR : 0 ≤ R := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hW0
    rw [abs_le]
    constructor
    · by_contra! hh
      have : (k+1)*m ≤ (k+1)*W := mul_le_mul_of_nonpos_left h1 (by linarith)
      nlinarith
    · by_contra! hh
      have : k*W ≤ k*m := mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
  · push_cast
    rw [abs_le]
    constructor <;> linarith

/-- A long path extended to the grid of times and sites. -/
lemma outer {X : AxisZ} (hX : Cutting X) {S : Scales} {v a T g A R q : ℝ} {y : ℤ}
    (hg0 : 0 < g) (hgT : 8*g ≤ T) (hWg : 1 ≤ S.W g) (hratio : A*S.W T ≤ R*S.W g)
    (join : ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T →
      g ≤ time d - time c → time d - time c ≤ 2*g →
      ∀ i j : ℤ, |(j:ℝ)-i| ≤ 2*S.W g → min |(i:ℝ)-y| |(j:ℝ)-y| ≤ A * S.W T →
        ∃ p, Endpoints X none c d i j p ∧ p.cost v ≤ q)
    {p : History} (hp : p.Valid X none) (ha : a+T/4 ≤ time p.first)
    (hb : time p.last ≤ a+3*T/4) (hd : 2*g < time p.last-time p.first)
    (hi : |(p.start:ℝ)-y| ≤ A*S.W T) (hj : |(p.finish:ℝ)-y| ≤ A*S.W T) :
    ∃ (n₁ n₂ : ℕ) (k₁ k₂ : ℤ), n₁ ≤ ⌈T/g⌉₊ ∧ n₂ ≤ ⌈T/g⌉₊+2 ∧ |(k₁:ℝ)| ≤ R+1 ∧
      |(k₂:ℝ)| ≤ R+1 ∧ 0 < (n₂:ℝ)*g-n₁*g ∧ (n₂:ℝ)*g-n₁*g ≤ T ∧
      ∃ w, panel (a+n₁*g) (n₂*g-n₁*g) X w ∧ w.start = y+k₁*⌈S.W g⌉ ∧
        w.finish = y+k₂*⌈S.W g⌉ ∧ w.cost v ≤ p.cost v + 2*q := by
  let α := (time p.first-a)/g
  let β := (time p.last-a)/g
  have hα : α*g = time p.first-a := div_mul_cancel₀ _ hg0.ne'
  have hβ : β*g = time p.last-a := div_mul_cancel₀ _ hg0.ne'
  have hα2 : 2 ≤ α := (le_div_iff₀ hg0).mpr (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hg0.le
  have hn2 : 2 ≤ ⌊α⌋₊ := Nat.le_floor (by exact_mod_cast hα2)
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ α by linarith)) hg0.le
  have f2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one α) hg0
  have f3' := Nat.floor_le hβ0
  have f3 := mul_le_mul_of_nonneg_right f3' hg0.le
  have f4 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one β) hg0
  obtain ⟨n₁,hn₁,e₁⟩ : ∃ n₁ : ℕ, n₁+1 = ⌊α⌋₊ ∧ (n₁:ℝ)*g = ⌊α⌋₊*g-g := by
    refine ⟨⌊α⌋₊-1,by omega,?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e₂ : ((⌊β⌋₊+2:ℕ):ℝ)*g = ⌊β⌋₊*g+2*g := by push_cast; ring
  have u₅ : 0 ≤ (n₁:ℝ)*g := by positivity
  have hβT : ⌊β⌋₊ ≤ ⌈T/g⌉₊ := by
    exact_mod_cast f3'.trans ((div_le_div_of_nonneg_right
      (show time p.last-a ≤ T by linarith) hg0.le).trans (Nat.le_ceil _))
  have hαβ : ⌊α⌋₊ ≤ ⌊β⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hg0.le)
  obtain ⟨k₁,hk₁,hi'⟩ := site_near hWg (hi.trans hratio)
  obtain ⟨k₂,hk₂,hj'⟩ := site_near hWg (hj.trans hratio)
  obtain ⟨p₁,⟨h1,h2,h3⟩,h4⟩ := join (before (a+n₁*g)) p.first (.inl rfl) hp.1
    (show a ≤ a+n₁*g by linarith) (by linarith)
    (show g ≤ time p.first-(a+n₁*g) by linarith)
    (show time p.first-(a+n₁*g) ≤ 2*g by linarith) _ p.start hi' ((min_le_right _ _).trans hi)
  obtain ⟨p₂,⟨h5,h6,h7⟩,h8⟩ := join p.last (before (a+(⌊β⌋₊+2:ℕ)*g)) hp.2.1 (.inl rfl)
    (by linarith) (show a+(⌊β⌋₊+2:ℕ)*g ≤ a+T by linarith)
    (show g ≤ a+(⌊β⌋₊+2:ℕ)*g-time p.last by linarith)
    (show a+(⌊β⌋₊+2:ℕ)*g-time p.last ≤ 2*g by linarith) p.finish _
    (by rw [abs_sub_comm]; exact hj') ((min_le_left _ _).trans hj)
  obtain ⟨w₁,w₂⟩ := Diameter.splice_two hX h1 ⟨hp,rfl,rfl⟩ h3
  obtain ⟨w₃,w₄⟩ := Diameter.splice_two hX w₁ h5 (w₂.trans h6.symm)
  refine ⟨n₁,⌊β⌋₊+2,k₁,k₂,by omega,by omega,hk₁,hk₂,by linarith,by linarith,(p₁.join p).join p₂,?_,h2,
    w₄.trans h7,?_⟩
  · unfold panel
    rw [show a+n₁*g+((⌊β⌋₊+2:ℕ)*g-n₁*g) = a+(⌊β⌋₊+2:ℕ)*g by ring]
    exact w₃
  · rw [Variables.cost_join _ (w₁.2.2.trans h5.2.1.symm),Variables.cost_join _ h1.2.2]
    linarith

theorem box {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hc : Costs P f S v) {A η θ : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hθ : 0 < θ) :
    ∃ ζ T₁ : ℝ, 0 < ζ ∧ S.t₀ ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      (∀ l, 0 < l → l ≤ T → ∀ b i j,
        odds (P.map f) b l (v 0) (-(η*S.B T)) {i} {j} < ζ) →
      ∀ a y, P.real {w | ¬ Low S (v 0) (2*η*S.B T) a T y A (f w)} ≤ θ := by
  classical
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have ht0 := hS.t₀_pos
  have hb0 := (hS.a_pos.trans hS.ab).le
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < θ/2 by positivity)
  obtain ⟨K,hK,hsmall⟩ := GainSmall.costs (ε := 1/8) hS hF (by norm_num) hC hu hA k
  have ha2 : 0 < S.a/2 := half_pos hS.a_pos
  -- the mesh
  obtain ⟨τ,hτ,hτ4,hKτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧ K*τ^(S.a/2) ≤ η/4 := by
    let x := η/(4*K)
    have hx : 0 < x := by positivity
    refine ⟨min (1/4) (x^(S.a/2)⁻¹),lt_min (by norm_num) (Real.rpow_pos_of_pos hx _),
      min_le_left _ _,?_⟩
    have h1 : (min (1/4) (x^(S.a/2)⁻¹))^(S.a/2) ≤ x := by
      refine (Real.rpow_le_rpow (le_min (by norm_num) (Real.rpow_nonneg hx.le _))
        (min_le_right _ _) ha2.le).trans_eq ?_
      rw [← Real.rpow_mul hx.le,inv_mul_cancel₀ ha2.ne',Real.rpow_one]
    calc _ ≤ K*x := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = η/4 := by simp only [x]; field_simp
  let ρ := S.R * (2/τ)^S.b
  have hρ : 0 < ρ := mul_pos (zero_lt_one.trans_le hS.R_ge) (by positivity)
  let J := ⌈2/τ⌉₊+3
  let M := ⌈A*ρ^2+1⌉
  let G := (Finset.range J ×ˢ Finset.range J) ×ˢ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M)
  let ζ := θ/(2*(G.card+1))
  have hζ : 0 < ζ := by positivity
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp ((hsmall τ hτ (by linarith)).and
    (hS.grow.eventually_ge_atTop (8/η)))
  refine ⟨ζ,max T₁ S.t₀,hζ,le_max_right _ _,?_⟩
  intro T hT none a y
  obtain ⟨⟨hg,hBg,hsm⟩,hBT8⟩ := hT₁ T ((le_max_left _ _).trans hT)
  have hTt : S.t₀ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := ht0.trans_le hTt
  have hBT := hS.pos T hT0
  have h2B : 2 ≤ η/4*S.B T := by
    have := (div_le_iff₀ hη).mp hBT8
    linarith
  set g := τ*T/2 with hgdef
  have hg0 : 0 < g := ht0.trans_le hg
  have hTg : T/g = 2/τ := by rw [hgdef]; field_simp
  have hBg0 := hS.pos g hg0
  have hWg : 1 ≤ S.W g := one_le_pow₀ hBg
  have hratio : S.W T ≤ ρ^2*S.W g := by
    have hgT : g ≤ T := by rw [hgdef]; nlinarith
    have h1 := (hS.ratios g T hg hgT).2.1
    rw [hTg] at h1
    have h2 : S.B T ≤ ρ*S.B g := (div_le_iff₀ hBg0).mp h1
    change S.B T^2 ≤ ρ^2*S.B g^2
    rw [← mul_pow]; exact pow_le_pow_left₀ hBT.le h2 2
  let c : ℤ → ℤ := fun k => y+k*⌈S.W g⌉
  let len : ℕ × ℕ → ℝ := fun j => (j.2:ℝ)*g-j.1*g
  let E : (ℕ × ℕ) × (ℤ × ℤ) → Set AxisZ := fun i =>
    if 0 < len i.1 ∧ len i.1 ≤ T then
      (links_read (a+i.1.1*g) (len i.1) (v 0) (-(η*S.B T)) {c i.2.1} {c i.2.2} univ).choose
    else ∅
  have mE : ∀ i, MeasurableSet (E i) := by
    intro i
    simp only [E]
    split
    exacts [(odds_reads _ _ _ _ _ _).1,.empty]
  have hE : ∀ i, P.real (f ⁻¹' E i) ≤ ζ := by
    intro i
    simp only [E]
    split
    · rename_i h
      have h1 := (none _ h.1 h.2 (a+i.1.1*g) (c i.2.1) (c i.2.2)).le
      unfold odds at h1
      rwa [measureReal_def,Measure.map_apply mf (odds_reads _ _ _ _ _ _).1] at h1
    · simpa using hζ.le
  have hall : P.real ({w | ¬ CostComparison S (v 0) F (1/8) C k a T y u (f w)} ∪
      ⋃ i ∈ G, f ⁻¹' E i) ≤ θ := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 := (hprob T hTt a y u hu).trans hu'
    have h2 : P.real (⋃ i ∈ G, f ⁻¹' E i) ≤ θ/2 := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun i _ => hE i).trans ?_)
      rw [nsmul_eq_mul]
      simp only [ζ]
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hall
  filter_upwards [reg] with w hw hlow
  by_contra hcon
  have hcon' : w ∉ ({w | ¬ CostComparison S (v 0) F (1/8) C k a T y u (f w)} ∪
      ⋃ i ∈ G, f ⁻¹' E i) := hcon
  rw [mem_union,not_or] at hcon'
  obtain ⟨hcc,hno⟩ := hcon'
  have hcc' := not_not.mp hcc
  obtain ⟨short,join⟩ := hsm a y _ hcc'
  apply hlow
  intro p hp ha hb hi hj
  by_contra! hpc
  have hKB : K*τ^(S.a/2)*S.B T ≤ η/4*S.B T := mul_le_mul_of_nonneg_right hKτ hBT.le
  rcases le_or_gt p.duration (τ*T) with hd | hd
  · have := short p hp (by linarith) (by linarith) hd ((min_le_left _ _).trans hi)
    linarith [mul_pos hη hBT]
  have hτT : τ*T = 2*g := by rw [hgdef]; ring
  have hgT : 8*g ≤ T := by rw [hgdef]; nlinarith
  rw [hτT] at join
  obtain ⟨n₁,n₂,k₁,k₂,m₁,m₂,m₃,m₄,hl1,hl2,q,hq,h1,h2,h3⟩ := outer (cut _ hw) (R := A*ρ^2)
    hg0 hgT hWg ((mul_le_mul_of_nonneg_left hratio hA).trans_eq (by ring)) join hp ha hb
    (hτT ▸ hd) hi hj
  rw [hTg] at m₁ m₂
  have hin : ∀ k : ℤ, |(k:ℝ)| ≤ A*ρ^2+1 → k ∈ Finset.Icc (-M) M := by
    intro k hk
    have : ((|k|:ℤ):ℝ) ≤ M := by rw [Int.cast_abs]; exact hk.trans (Int.le_ceil _)
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast this))
  apply hno
  refine mem_iUnion₂.mpr ⟨((n₁,n₂),(k₁,k₂)),?_,?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,
      Finset.mem_product.mpr ⟨hin _ m₃,hin _ m₄⟩⟩ <;> simp only [J] <;> omega
  · change f w ∈ E _
    simp only [E,len]
    rw [ite_eq_left ⟨hl1,hl2⟩]
    refine ((odds_reads _ _ _ _ _ _).2 _ hw).mpr ?_
    rintro i rfl j rfl
    exact ⟨q,⟨hq,fun _ _ => mem_univ _⟩,h1,h2,by linarith⟩

end TetrominoDeposition.Shells.GainBox
