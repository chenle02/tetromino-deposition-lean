/-
Le Chen. The raw sizes. One use of the bound for subintervals on the
whole sticky horizon controls the reached sites and the centred free continuations at all
ages. Book, Chapter 19: E:mix-21 as used in L:mix-cuts Step 1.
-/
module

public import TetrominoDeposition.Mix.CutWitnessTarget
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.RedrawClosure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.CutWitness

open Ages (Diagram)
open Exchange Graphical
open Bridge (clock clock_eq clock_coe ends_iff score_line noise_law)

/-- The rewards of a path are at most r for each choice. -/
lemma noise_part {r : ℝ} (hr : 0 ≤ r) {n : Counts} {w : Noise} {a t : Time} {e : Bool} {x y : ℤ}
    {c : List ℤ} {q : ℝ} (h : NoiseRoute r n w a e t x c y q) :
    ∃ q₀, NoiseRoute 0 n w a e t x c y q₀ ∧ |q - q₀| ≤ r * c.length := by
  induction h with
  | stop no => exact ⟨_,.stop no,by simp⟩
  | @step e t x u c rest y q hu hit last hc _ ih =>
    obtain ⟨q₀,h,hq⟩ := ih
    refine ⟨_,.step hu hit last hc h,?_⟩
    rw [abs_le] at hq ⊢
    push_cast [List.length_cons]
    split_ifs <;> constructor <;> nlinarith

variable {S : Type*} [MeasurableSpace S]

/-- The test of the bound for subintervals on the ages [0,B]. -/
def Calm (X : Diagram S) (ω : S) (R : ℝ) (B : Time) (Y : Finset ℤ) : Prop :=
  ∀ x ∈ Y, ∀ t ∈ Icc 0 B, ∀ a ∈ Icc 0 t,
    ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
      NoiseRoute 0 (eClocks X ω) (sNoise X ω) a e t x c y q →
        (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R

lemma root_le_one (X : Diagram S) : X.d ≤ 1 := Real.sqrt_le_one.2 X.α.2.2

/-- The centred free continuations. -/
lemma score_calm (X : Diagram S) {ω : S} (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    {R : ℝ} {B : Time} {Y : Finset ℤ} (h : Calm X ω R B Y) {s : Time} (hs : s ≤ B)
    {x : ℤ} (hx : x ∈ Y) :
    |X.score 0 s 0 x ω| ≤ 50 * R := by
  have hd0 : 0 ≤ X.d := Real.sqrt_nonneg _
  obtain ⟨⟨c,y,q⟩,hr,e⟩ := (score_line X hn hd 0 s x 0).1
  simp only [noiseRoutes,mem_ofPred_eq,zero_add] at hr
  obtain ⟨q₀,h₀,hq⟩ := noise_part hd0 hr
  obtain ⟨h1,-,h2⟩ := h x hx s ⟨zero_le,hs⟩ 0 ⟨le_rfl,zero_le⟩ true c y q₀ h₀
  have e' : X.score 0 s 0 x ω = q := by simpa using e.symm
  have h3 : X.d * c.length ≤ 1 * c.length :=
    mul_le_mul_of_nonneg_right (root_le_one X) (Nat.cast_nonneg _)
  rw [e']
  rw [abs_le] at hq h2 ⊢
  constructor <;> linarith

/-- The reached sites. -/
lemma reach_calm (X : Diagram S) {ω : S} (hn : good (X.N ω)) {R T : ℝ} (hT : 0 ≤ T) (hR : T ≤ R)
    {Y : Finset ℤ} (h : Calm X ω R T.toNNReal Y) {l : Ordered.Offers} (hl : StartsIn T l)
    (hY : ∀ x : ℤ, |(x : ℝ)| ≤ T → x ∈ Y) :
    PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤ 31 * R := by
  refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨q,x,st,h0,-,hst,hp,rfl⟩
  have hs : |(st : ℝ)| ≤ T := by
    rcases hst with rfl | ⟨k,rfl⟩
    exacts [hl.1,(hl.2 k).2]
  have hB : X.physical T = clock X T.toNNReal := by rw [← clock_eq,Real.coe_toNNReal T hT]
  set v : Time := (T / X.α - q).toNNReal with hv
  have hvB : v ≤ clock X T.toNNReal := by
    rw [← hB]
    exact Real.toNNReal_le_toNNReal (by linarith)
  set a : Time := (clock X).symm v with ha
  have haB : a ≤ T.toNNReal := by rw [ha,OrderIso.symm_apply_le]; exact hvB
  have ev : clock X a = v := (clock X).apply_symm_apply v
  have eB : a + (T.toNNReal - a) = T.toNNReal := add_tsub_cancel_of_le haB
  have hne : (Cell.weightsAt (X.N ω) (Cell.marks (X.B ω)) v (X.physical T) x st).Nonempty := by
    by_contra hc
    exact hp (by simp [Cell.passage,hc])
  obtain ⟨z,hz⟩ := hne
  obtain ⟨c,hc⟩ := (ends_iff X hn.1 a (T.toNNReal - a) x st _).mpr
    ⟨z,by rw [eB,ev,← hB]; exact hz,rfl⟩
  rw [eB] at hc
  simp only [noiseRoutes,mem_ofPred_eq] at hc
  obtain ⟨q₀,h₀,-⟩ := noise_part (Real.sqrt_nonneg _) hc
  have h1 := (h st (hY st hs) _ ⟨zero_le,le_rfl⟩ a ⟨zero_le,haB⟩ true c x q₀ h₀).2.1
  rw [abs_le] at h1 hs ⊢
  constructor <;> linarith

/-- E:mix-21 on the whole horizon, in the form of L:mix-cuts Step 1. -/
theorem cutSizes.{v} : CutSizes.{v} := by
  intro S _ X T y hT hy hR l hl
  set R := T + y with hRd
  set M : ℤ := ⌊32 * R + 5⌋ with hM
  let Y : Finset ℤ := Finset.Icc (-M) M
  have hTB : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
  have mem {x : ℤ} (hx : |(x : ℝ)| ≤ 32 * R + 5) : x ∈ Y := by
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    have h3 : -x ≤ M := Int.le_floor.mpr (by push_cast; linarith)
    exact Finset.mem_Icc.2 ⟨by omega,Int.le_floor.mpr h2⟩
  have card : (Y.card : ℝ) ≤ 64 * R + 11 := by
    have h0 : 0 ≤ M := Int.floor_nonneg.mpr (by linarith)
    have h1 : ((Y.card : ℤ) : ℝ) = 2 * M + 1 := by
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [Int.cast_natCast] at h1
    linarith [Int.floor_le (32 * R + 5)]
  have bound := redrawBound S X.law (eClocks X) (sNoise X) (noise_law X).toStickyNoise R 0
    T.toNNReal Y hR zero_le (by rw [hTB,NNReal.coe_zero]; linarith)
  have cover : ∀ᵐ ω ∂X.law, ω ∈ {ω | ¬ (PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T)
      (T / X.α) l ≤ 31 * R ∧ ∀ s ∈ Icc 0 T, ∀ x : ℤ, |(x : ℝ)| ≤ 32 * R + 5 →
        |X.score 0 s 0 x ω| ≤ 50 * R)} → ω ∈ {ω | ¬ Calm X ω R T.toNNReal Y} := by
    filter_upwards [Cell.search_event X.clocks.1] with ω hω bad h
    refine bad ⟨reach_calm X hω.1 hT (by linarith) h hl fun x hx => mem (by linarith),?_⟩
    rintro s ⟨h0,h1⟩ x hx
    exact score_calm X hω.1 hω.2 h (s := ⟨s,h0⟩) (NNReal.le_toNNReal_of_coe_le h1) (mem hx)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)) ?_
  refine le_trans (show X.law.real {ω | ¬ Calm X ω R T.toNNReal Y} ≤ _ from bound) ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end TetrominoDeposition.Mix.CutWitness
