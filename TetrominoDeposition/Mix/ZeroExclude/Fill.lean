/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 3d: over a long time the best path stays in
its strip, so one of k equal pieces of time has a path of small loss in a strip. Many strips are
independent, and so such a path exists in a box with probability close to one.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Tube
public import TetrominoDeposition.Mix.ZeroRaysTarget
public import TetrominoDeposition.Speed.AffineTimesProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails ZeroRays

section Cut

variable {n : Counts} {w : Noise} {σ : ℕ → Time} {v G ρ : ℝ}

lemma route_none (n : Counts) (w : Noise) (t : Time) (y : ℤ) :
    ∃ q, NoiseRoute 0 n w t true t y [] y q :=
  ⟨_,.stop fun _ hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)⟩

/-- One of j steps of time has at most its share of the loss. -/
lemma pieces (hσ : Monotone σ) (j : ℕ) {y x : ℤ} {cs : List ℤ} {q : ℝ}
    (h : NoiseRoute 0 n w (σ 0) true (σ j) y cs x q)
    (hq : -(j * ρ) < q + v * ((x : ℝ) - y) - ((σ j : ℝ) - σ 0) * G) :
    ∃ i < j, ∃ (l₁ l₂ l₃ : List ℤ) (y' x' : ℤ) (q₁ q₂ q₃ : ℝ),
      NoiseRoute 0 n w (σ (i+1)) true (σ j) y l₁ y' q₁ ∧
      NoiseRoute 0 n w (σ i) true (σ (i+1)) y' l₂ x' q₂ ∧
      NoiseRoute 0 n w (σ 0) true (σ i) x' l₃ x q₃ ∧ cs = l₁ ++ (l₂ ++ l₃) ∧
      -ρ < q₂ + v * ((x' : ℝ) - y') - ((σ (i+1) : ℝ) - σ i) * G := by
  induction j generalizing y cs q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hop_self ⟨cs,h⟩
    simp at hq
  | succ j ih =>
    have h0 : σ 0 ≤ σ j := hσ (Nat.zero_le j)
    have h1 : σ j ≤ σ (j+1) := hσ (Nat.le_succ j)
    obtain ⟨l,m,z,q₁,q₂,g₁,g₂,el,rfl⟩ := route_split h0 h (.inl ⟨rfl,h1⟩)
    by_cases big : -ρ < q₁ + v * ((z : ℝ) - y) - ((σ (j+1) : ℝ) - σ j) * G
    · obtain ⟨q₀,g₀⟩ := route_none n w (σ (j+1)) y
      exact ⟨j,Nat.lt_succ_self j,[],l,m,y,z,q₀,q₁,q₂,g₀,g₁,g₂,by simpa using el,big⟩
    · obtain ⟨i,hi,l₁,l₂,l₃,y',x',p₁,p₂,p₃,f₁,f₂,f₃,em,hb⟩ := ih g₂ (by
        push_cast at hq
        push Not at big
        linarith)
      exact ⟨i,hi.trans (Nat.lt_succ_self j),l ++ l₁,l₂,l₃,y',x',q₁ + p₁,p₂,p₃,
        g₁.join (show before true (σ j) (σ (j+1)) from h1) (hσ hi) f₁,f₂,f₃,
        by rw [el, em, List.append_assoc],hb⟩

end Cut

/-! ### The staircase about a line -/

/-- The number of steps of the staircase. -/
def rungs (ν : ℝ) (T : Time) : ℕ := ⌈|ν| * T⌉₊ + 1

def rung (ν : ℝ) (T : Time) (j : ℕ) : Time := j * (T / rungs ν T)

lemma rungs_pos (ν : ℝ) (T : Time) : 0 < rungs ν T := Nat.succ_pos _

lemma rung_mono (ν : ℝ) (T : Time) : Monotone (rung ν T) := fun i j hij => by
  unfold rung
  gcongr

lemma rung_zero (ν : ℝ) (T : Time) : rung ν T 0 = 0 := by simp [rung]

lemma rung_top (ν : ℝ) (T : Time) : rung ν T (rungs ν T) = T := by
  have : (rungs ν T : ℝ≥0) ≠ 0 := by exact_mod_cast (rungs_pos ν T).ne'
  unfold rung
  field_simp

/-- The line moves by at most one site in a step. -/
lemma rung_step (ν : ℝ) (T : Time) {j : ℕ} {u : ℝ} (h₁ : rung ν T j ≤ u)
    (h₂ : u ≤ rung ν T (j+1)) : |ν * (u - rung ν T j)| ≤ 1 := by
  have hK : (0 : ℝ) < rungs ν T := by exact_mod_cast rungs_pos ν T
  have e : (rung ν T (j+1) : ℝ) - rung ν T j = T / rungs ν T := by
    simp only [rung, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
    push_cast; ring
  have hc : |ν| * T ≤ rungs ν T := by
    have := Nat.le_ceil (|ν| * (T : ℝ))
    simp only [rungs]; push_cast; linarith
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
  calc _ ≤ |ν| * (T / rungs ν T) := by gcongr; linarith
    _ = |ν| * T / rungs ν T := by ring
    _ ≤ 1 := (div_le_one hK).mpr hc

/-- The sites within R + 2 of the line in each step. -/
def lane (ν R : ℝ) (T : Time) (j : ℕ) : Set ℤ := {z | |(z : ℝ) - ν * (T - rung ν T j)| ≤ R + 2}

section Fill

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {ν : ℝ}

/-- A path over T in the strip of width R with loss below ρ, moved by a and p. -/
def good_tube (g : ℝ → ℝ) (ν v R ρ : ℝ) (T : Time) (N : Ω → Counts) (W : Ω → Noise) (a : Time)
    (p : ℤ) : Set Ω :=
  tube (lane ν R T) (rung ν T) (rungs ν T) {y | |(y : ℝ)| ≤ R + 1} {x | |(x : ℝ) - ν * T| ≤ R + 1}
    (fun y x => -ρ - v * ((x : ℝ) - y) + T * g v) N W a p

/-- **One strip.** -/
theorem one_tube (h : BrownianClocks P N W) {v R ρ : ℝ} {k : ℕ} (T : Time) (hR : R < k * ρ)
    (hE : ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → InStrip g N W v ν (k * T) R ω) :
    1 / 2 ≤ k * P.real (good_tube g ν v R ρ T N W 0 0) := by
  obtain ⟨E,-,hE,strip⟩ := hE
  let σ (i : ℕ) : Time := i * T
  let c (i : ℕ) : ℤ := ⌊ν * (((k : ℝ) - i - 1) * T)⌋
  have hσ : Monotone σ := fun i j hij => by simp only [σ]; gcongr
  have top : ((k : ℝ) * (T : ℝ)).toNNReal = σ k := by
    rw [← NNReal.coe_natCast, ← NNReal.coe_mul, Real.toNNReal_coe]
  have sub : ∀ᵐ ω ∂P, ω ∈ E →
      ω ∈ ⋃ i ∈ Finset.range k, good_tube g ν v R ρ T N W (σ i) (c i) := by
    filter_upwards [strip,paths_good h] with ω hs hω hωE
    obtain ⟨p,hp,-,loss,line⟩ := hs hωE
    rw [top] at hp line
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hp' : NoiseRoute 0 (N ω) (W ω) (σ 0) true (σ k) 0 p.1 p.2.1 p.2.2 := by rw [hσ0]; exact hp
    have site (s : Time) (hsk : s ≤ σ k) (l₁ l₂ : List ℤ) (z x' : ℤ) (q₁ q₂ : ℝ)
        (f₁ : NoiseRoute 0 (N ω) (W ω) s true (σ k) 0 l₁ z q₁)
        (f₂ : NoiseRoute 0 (N ω) (W ω) (σ 0) true s z l₂ x' q₂) (e : p.1 = l₁ ++ l₂) :
        |(z : ℝ) - ν * (k * T - s)| ≤ R := by
      rw [hσ0] at f₂
      have hsk' : (s : ℝ) ≤ k * T := by
        have : (s : ℝ) ≤ (σ k : ℝ) := NNReal.coe_le_coe.mpr hsk
        simpa [σ] using this
      exact line s hsk' (l₁,z,q₁) f₁ (l₂,x',q₂) f₂ e
    obtain ⟨i,hi,l₁,l₂,l₃,y',x',q₁,q₂,q₃,f₁,f₂,f₃,el,small⟩ := pieces (ρ := ρ) (v := v) (G := g v)
      hσ k hp' (by
        have : (σ k : ℝ) - σ 0 = k * T := by simp [σ]
        rw [this]; push_cast; linarith)
    have hik : i + 1 ≤ k := hi
    have e₁ : ((σ (i+1) : Time) : ℝ) = (i + 1) * T := by simp [σ]
    have e₂ : ((σ i : Time) : ℝ) = i * T := by simp [σ]
    have hy := site (σ (i+1)) (hσ hik) l₁ (l₂ ++ l₃) y' _ _ _ f₁
      (f₂.join (show before true (σ i) (σ (i+1)) from hσ (Nat.le_succ i)) (hσ (Nat.zero_le i)) f₃)
      el
    have hx := site (σ i) (hσ hi.le) (l₁ ++ l₂) l₃ x' _ _ _
      (f₁.join (show before true (σ (i+1)) (σ k) from hσ hik) (hσ (Nat.le_succ i)) f₂) f₃
      (by rw [el, List.append_assoc])
    have c₁ : (c i : ℝ) ≤ ν * (((k : ℝ) - i - 1) * T) := Int.floor_le _
    have c₂ : ν * (((k : ℝ) - i - 1) * T) < c i + 1 := Int.lt_floor_add_one _
    rw [e₁] at hy
    rw [e₂] at hx
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    simp only [mem_iUnion, good_tube, tube]
    refine ⟨i,Finset.mem_range.mpr hi,y' - c i,?_,x' - c i,?_,?_⟩
    · change |((y' - c i : ℤ) : ℝ)| ≤ R + 1
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · change |((x' - c i : ℤ) : ℝ) - ν * T| ≤ R + 1
      push_cast
      rw [abs_le]
      constructor <;> linarith
    rw [sub_add_cancel, sub_add_cancel]
    have t₀ : σ i + rung ν T 0 = σ i := by rw [rung_zero, add_zero]
    have t₁ : σ i + rung ν T (rungs ν T) = σ (i+1) := by
      rw [rung_top]; simp only [σ]; push_cast; ring
    refine confined_of_route (q := q₂) (cs := l₂)
      (fun r s hrs => add_le_add_right (rung_mono ν T hrs) (σ i)) hω ?_ ?_ ?_
    · rw [t₀, t₁]; exact f₂
    · rw [e₁, e₂] at small
      push_cast
      linarith
    · intro r hr u hu₁ hu₂ m₁ m₂ z p₁ p₂ g₁ g₂ em
      rw [t₁] at g₁
      rw [t₀] at g₂
      have hiu : σ i ≤ u := le_self_add.trans hu₁
      have hui : u ≤ σ (i+1) := by
        refine hu₂.trans ?_
        rw [← t₁]
        exact add_le_add_right (rung_mono ν T hr) (σ i)
      have hz := site u (hui.trans (hσ hik)) (l₁ ++ m₁) (m₂ ++ l₃) z _ _ _
        (f₁.join (show before true (σ (i+1)) (σ k) from hσ hik) hui g₁)
        (g₂.join (show before true (σ i) u from hiu) (hσ (Nat.zero_le i)) f₃)
        (by rw [el, em]; simp only [List.append_assoc])
      have hu₁' : (σ i : ℝ) + rung ν T r ≤ u := by exact_mod_cast hu₁
      have hu₂' : (u : ℝ) ≤ σ i + rung ν T (r+1) := by exact_mod_cast hu₂
      rw [e₂] at hu₁' hu₂'
      have hd := rung_step ν T (j := r) (u := (u : ℝ) - i * T) (by linarith) (by linarith)
      obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
      obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
      change |((z - c i : ℤ) : ℝ) - ν * (T - rung ν T r)| ≤ R + 2
      push_cast
      rw [abs_le]
      constructor <;> linarith
  have le : P.real E ≤ ∑ i ∈ Finset.range k, P.real (good_tube g ν v R ρ T N W (σ i) (c i)) := by
    refine le_trans ?_ (measureReal_biUnion_finset_le _ _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  have eq (i : ℕ) : P.real (good_tube g ν v R ρ T N W (σ i) (c i)) =
      P.real (good_tube g ν v R ρ T N W 0 0) :=
    congrArg ENNReal.toReal (tube_prob h (rung_mono ν T) _ _)
  simp only [eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
  linarith

/-- **A box is filled.** With probability close to one some path from a box of size D(T) to a box of
size D(T) loses at most ε D(T) at the slope b + θ. -/
theorem fill (h : BrownianClocks P N W) {b η θ : ℝ} (hp : Paths g P N W b ν η)
    (hθ : θ = 0 ∨ θ = η / 4 ∨ θ = -(η / 4)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A T₀ : ℝ, 0 < A ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ ∀ᵐ ω ∂P, ω ∈ E → ∃ (y x : ℤ) (q : ℝ),
        Hop (N ω) (W ω) 0 T y x q ∧ |(y : ℝ)| ≤ A * scale g P N W b T ∧
          |(x : ℝ) - ν * T| ≤ A * scale g P N W b T ∧
          -(ε * scale g P N W b T) < q + (b + θ) * ((x : ℝ) - y) - T * g (b + θ) := by
  obtain ⟨m₁,m₂,m₃,m₄,C,hC,ev⟩ := hp
  obtain ⟨one,-,grow,-⟩ := Speed.affineTimes _ m₁ m₂ m₃ m₄
  obtain ⟨T₁,use⟩ := eventually_atTop.mp ev
  obtain ⟨k,hk1,hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ C * (k : ℝ) ^ ((3 : ℝ) / 4) < k * ε := by
    refine ⟨⌈(C / ε) ^ 4⌉₊ + 1,by omega,?_⟩
    set k : ℝ := ((⌈(C / ε) ^ 4⌉₊ + 1 : ℕ) : ℝ) with hk
    have h₁ : (C / ε) ^ 4 < k := by
      rw [hk]; push_cast
      linarith [Nat.le_ceil ((C / ε) ^ 4)]
    have k0 : 0 < k := lt_of_le_of_lt (by positivity) h₁
    have h₂ : C / ε < k ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_lt_rpow (by positivity) h₁ (show (0 : ℝ) < 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by
        norm_num, Real.rpow_one] at this
    have h₃ : k = k ^ ((3 : ℝ) / 4) * k ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add k0]; norm_num
    have h₄ : C < k ^ ((1 : ℝ) / 4) * ε := (div_lt_iff₀ hε).mp h₂
    have h₅ : 0 < k ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos k0 _
    calc C * k ^ ((3 : ℝ) / 4) < k ^ ((1 : ℝ) / 4) * ε * k ^ ((3 : ℝ) / 4) := by gcongr
      _ = k ^ ((3 : ℝ) / 4) * k ^ ((1 : ℝ) / 4) * ε := by ring
      _ = k * ε := by rw [← h₃]
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  let m : ℕ := ⌈2 * k / δ⌉₊ + 1
  have hm : 2 * k / δ ≤ m := by
    simp only [m]; push_cast
    linarith [Nat.le_ceil (2 * k / δ)]
  have m0 : (0 : ℝ) < m := by simp only [m]; positivity
  refine ⟨(m + 1) * (2 * C * k + 6),max 1 T₁,by positivity,le_max_left _ _,fun T hT => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hkT : (T : ℝ) ≤ k * T := le_mul_of_one_le_left (by linarith) k1
  set D := scale g P N W b T with hD
  have D1 : 1 ≤ D := one T hT1
  set R := C * scale g P N W b (k * T) with hR
  have g₁ : scale g P N W b (k * T) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) * D := grow T hT1 k k1
  have R3 : R ≤ C * ((k : ℝ) ^ ((3 : ℝ) / 4) * D) := mul_le_mul_of_nonneg_left g₁ hC.le
  have R0 : 0 ≤ R := mul_nonneg hC.le (zero_le_one.trans (one _ (hT1.trans hkT)))
  have R1 : R < k * (ε * D) := by
    calc R ≤ C * ((k : ℝ) ^ ((3 : ℝ) / 4) * D) := R3
      _ = C * (k : ℝ) ^ ((3 : ℝ) / 4) * D := by ring
      _ < k * ε * D := by gcongr
      _ = _ := by ring
  have R2 : R ≤ C * k * D := by
    have : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ k := by
      simpa using Real.rpow_le_rpow_of_exponent_le k1 (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    calc R ≤ C * ((k : ℝ) ^ ((3 : ℝ) / 4) * D) := R3
      _ ≤ C * (k * D) := by gcongr
      _ = _ := by ring
  have base := one_tube (ν := ν) (v := b + θ) h T R1
    (use (k * T) (((le_max_right _ _).trans hT).trans hkT) θ hθ)
  let L : ℤ := ⌈2 * (R + 2)⌉ + 1
  have L1 : 2 * (R + 2) < L := by
    simp only [L]; push_cast
    linarith [Int.le_ceil (2 * (R + 2))]
  have L2 : (L : ℝ) ≤ 2 * R + 6 := by
    simp only [L]; push_cast
    linarith [Int.ceil_lt_add_one (2 * (R + 2))]
  let G (i : ℕ) : Set Ω := good_tube g ν (b + θ) R (ε * D) T N W 0 (i * L)
  have hs : StickyNoise P N W := (mix h).toStickyNoise
  have mG (i : ℕ) : MeasurableSet (G i) := tube_meas hs _ _
  have pG (i : ℕ) : 1 / (2 * k) ≤ P.real (G i) := by
    have e : P.real (G i) = P.real (good_tube g ν (b + θ) R (ε * D) T N W 0 0) :=
      congrArg ENNReal.toReal (tube_prob h (rung_mono ν T) _ _)
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have iG (i j : ℕ) (hij : i ≠ j) : IndepSet (G i) (G j) P := by
    refine tube_indep h (rung_mono ν T) fun r => Set.disjoint_left.mpr fun z hz hz' => ?_
    have hz₁ : |((z - i * L : ℤ) : ℝ) - ν * (T - rung ν T r)| ≤ R + 2 := hz
    have hz₂ : |((z - j * L : ℤ) : ℝ) - ν * (T - rung ν T r)| ≤ R + 2 := hz'
    push_cast at hz₁ hz₂
    have hd : |((i : ℝ) - j) * L| ≤ 2 * (R + 2) := by
      obtain ⟨a₁,a₂⟩ := abs_le.mp hz₁
      obtain ⟨a₃,a₄⟩ := abs_le.mp hz₂
      rw [abs_le]
      constructor <;> linarith
    have hone : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
      exact_mod_cast this
    have L0 : (0 : ℝ) < L := by linarith
    rw [abs_mul, abs_of_pos L0] at hd
    nlinarith
  have none := none_le mG iG (r := 1 / (2 * k)) (by positivity) (m := m) (Nat.succ_pos _) pG
  refine ⟨⋃ i ∈ Finset.range m, G i,Finset.measurableSet_biUnion _ fun i _ => mG i,?_,?_⟩
  · have hc : (⋂ i ∈ Finset.range m, (G i)ᶜ) = (⋃ i ∈ Finset.range m, G i)ᶜ := by
      simp only [compl_iUnion]
    rw [hc, probReal_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun i _ => mG i)] at none
    have : 1 / (m * (1 / (2 * (k : ℝ)))) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hm
      calc (1 : ℝ) = 2 * k * (1 / (2 * k)) := by field_simp
        _ ≤ m * δ * (1 / (2 * k)) := by gcongr
        _ = _ := by ring
    linarith
  · filter_upwards [paths_good h] with ω hω hωE
    simp only [mem_iUnion, G, good_tube, tube, Finset.mem_range] at hωE
    obtain ⟨i,hi,y,hy,x,hx,hc⟩ := hωE
    obtain ⟨q,hq,hop⟩ := hop_of_confined
      (fun r s hrs => add_le_add_right (rung_mono ν T hrs) 0) hω hc
    simp only [zero_add, rung_zero, rung_top] at hop
    have hy' : |(y : ℝ)| ≤ R + 1 := hy
    have hx' : |(x : ℝ) - ν * T| ≤ R + 1 := hx
    have hiL : (i : ℝ) * L ≤ m * (2 * R + 6) := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi.le
      gcongr
    have hiL0 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have size : R + 1 + m * (2 * R + 6) ≤ (m + 1) * (2 * C * k + 6) * D := by
      have : 2 * R + 6 ≤ (2 * C * k + 6) * D := by nlinarith
      calc R + 1 + m * (2 * R + 6) ≤ (m + 1) * (2 * R + 6) := by linarith
        _ ≤ (m + 1) * ((2 * C * k + 6) * D) := by gcongr
        _ = _ := by ring
    refine ⟨y + i * L,x + i * L,q,hop,?_,?_,?_⟩
    · push_cast
      obtain ⟨a₁,a₂⟩ := abs_le.mp hy'
      rw [abs_le]; constructor <;> linarith
    · push_cast
      obtain ⟨a₁,a₂⟩ := abs_le.mp hx'
      rw [abs_le]; constructor <;> linarith
    · push_cast
      linarith

end Fill

end TetrominoDeposition.Mix.ZeroExclude
