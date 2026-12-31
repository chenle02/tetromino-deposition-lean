/-
Le Chen. Second part: the proof of `MaximaSupply` (L:mix-maxima,
L:mix-a26 and E:mix-35) from the comparison of squares and the mixed moment.
-/
module

public import TetrominoDeposition.Mix.BlocksClosure
public import TetrominoDeposition.Mix.Blocks.Short

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Gaussian (offered radius Walk ProfileBounds SquaresBound increment)
open Blocks

namespace Blocks

/-- The bounds of L:mix-profile in the form that the Gaussian comparison reads. -/
lemma profile_bounds {S : Type*} [MeasurableSpace S] {X : Diagram S} {ν : Measure (Profile ℝ)}
    (hν : X.FlatLimit ν) (inv : X.Invariant ν) {h C : ℝ}
    (low : ∀ m : ℕ, 1 ≤ m → h * Real.sqrt m ≤ ∫ P, |P m| ∂ν)
    (up : ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Integrable (fun P => Gaussian.oscillation m y P ^ 4) ν ∧
      ∫ P, Gaussian.oscillation m y P ^ 4 ∂ν ≤ C * (m:ℝ) ^ (((4:ℕ):ℝ) / 2)) :
    ProfileBounds ν h C := by
  refine ⟨hν.2.1, fun i => ⟨(inv.1 i).1, (inv.1 i).2.1⟩, fun j => ?_, fun n hn =>
    ⟨low n hn, fun j => ?_⟩⟩
  · have e : (fun (P : Profile ℝ) i => P (j+i) - P j) =
        fun P => Ages.repin (Graphical.shift j P) := by
      funext P i
      simp [Ages.repin, Graphical.shift, add_comm]
    rw [e]
    exact (inv.1 j).2.2.map_eq
  · obtain ⟨a, b⟩ := up n j hn
    refine ⟨a, b.trans_eq ?_⟩
    rw [show ((4:ℕ):ℝ) / 2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

end Blocks

/-- **L:mix-maxima** and **L:mix-a26** with constants common to all fractions. -/
theorem maximaSupply.{v} : MaximaSupply.{v} := by
  intro hs ho hp hl hg hr hm
  have hb := blocksSupply hs ho hp hg hr
  obtain ⟨c, q, s₁, hc, hq, hs₁, scale⟩ := hs
  obtain ⟨U, hU⟩ := hp
  obtain ⟨h, hh, low⟩ := hl
  obtain ⟨δ, K, hδ, hδ2, hK, mixed⟩ := hm
  let C₄ : ℝ := max (U 4) 1
  have hC₄ : 0 < C₄ := lt_max_of_lt_right one_pos
  let K₈ : ℝ := max (U 8) 1
  have hK₈ : 0 < K₈ := lt_max_of_lt_right one_pos
  obtain ⟨common, squares, comparison⟩ := Gaussian.commonGaussian.{v}
  obtain ⟨lo, hi, V, hlo, hlohi, hV, common⟩ := common δ hδ hδ2 h C₄ K hh hC₄ hK
  have hβ : 0 < δ/8 := by positivity
  obtain ⟨p, squares⟩ := squares δ (δ/8) hβ (lt_min (by linarith) (by linarith))
  obtain ⟨Cb, m₀, hCb, -, blocks⟩ := hb p
  obtain ⟨Q₀, n₁, hQ₀, squares⟩ := squares V Cb m₀ hV hCb
  let Q : ℝ := max Q₀ ((2 * (1 + K₈) + 2 * (hi:ℝ) ^ 2) * ((n₁:ℝ) + 1) ^ ((1:ℝ)/28))
  have hQ : 0 < Q := lt_max_of_lt_left hQ₀
  obtain ⟨ρ, hρ, comparison⟩ := comparison δ hδ hδ2
  obtain ⟨A₀, N, hA₀, hN, comparison⟩ := comparison h C₄ K Q 1 hi hh hC₄ hK hQ
  -- the first moments within distance N, for the profile and for the walk
  let G : ℝ := ∫ z : ℝ, |z| ∂gaussianReal 0 hi
  have hG : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  let B : ℝ := Real.sqrt N * max (max (U 1) 0) G
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (hG.trans (le_max_right _ _))
  let W : ℝ := 2 * ((2 * N + 1) * B)
  have hW : 0 ≤ W := by positivity
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let C : ℝ := max A₀ (W * (N:ℝ) ^ ρ)
  have hC : 0 < C := lt_max_of_lt_left hA₀
  let K' : ℝ := C * (Real.sqrt 2 * c ^ (-(2*ρ)))
  have hK' : 0 < K' := by positivity
  refine ⟨lo, hi, δ, V, Q, ρ, C, 2*q*ρ, q*ρ, K', s₁, hlo, hlohi, hδ, hδ2, hV, hQ, hρ, hC,
    by positivity, by positivity, hK', hs₁, ?_⟩
  intro S _ X ν hν
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨inv, up⟩ := hU S X ν hν
  have prof : ProfileBounds ν h C₄ := profile_bounds hν inv (fun m hm => (low S X ν hν m hm).2)
    fun m y hm => by
      obtain ⟨a, b⟩ := up 4 m y (by norm_num) hm
      exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  obtain ⟨D, h1, h2, step⟩ := common ν prof (mixed S X ν hν)
  have e8 (l : ℕ) (x : ℤ) (hl : 1 ≤ l) (j : ℕ) :
      Integrable (fun P => |increment l x j P| ^ 8) ν ∧
        ∫ P, |increment l x j P| ^ 8 ∂ν ≤ K₈ := by
    obtain ⟨a, b⟩ := increment_eighth (P := ν) (W := id)
      (fun i => (measurable_pi_apply i).aemeasurable) hl (x + (j:ℤ)*l)
      (up 8 l (x + (j:ℤ)*l) (by norm_num) hl)
    exact ⟨a, b.trans (le_max_left _ _)⟩
  have sq : SquaresBound ν D (δ/8) Q 1 := squares_all (by linarith) hK₈ h2
    (squares ν D h C₄ prof step (blocks S X ν hν)) e8
  refine ⟨D, h1, h2, step, sq, fun ξ _ w => ?_⟩
  have all (r : ℕ) (hr1 : 1 ≤ r) (I : Finset ℤ) (hI : I.Nonempty) (sub : I ⊆ radius r)
      (f : ℤ → ℝ) : MaxClose ν ξ I hI f (C * Real.sqrt r * (r:ℝ) ^ (-ρ)) := by
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr1
    have pr : 0 ≤ (r:ℝ) ^ (-ρ) := by positivity
    rcases le_or_gt N r with big | small
    · obtain ⟨a, b, d⟩ := comparison ν D (hlo.trans_le h1) h2 prof (mixed S X ν hν) sq ξ w r big
        I hI sub f
      refine ⟨a, b, d.trans ?_⟩
      gcongr
      exact le_max_left _ _
    · have sub' : I ⊆ radius N := fun i hi => by
        have := Finset.mem_Icc.1 (sub hi)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      obtain ⟨a, a'⟩ := offered_near (μ := ν) (r := N) (B := B) (fun i hi => by
        refine ⟨(inv.1 i).1, ?_⟩
        obtain ⟨u, v⟩ := up 1 N 0 le_rfl hN
        simp only [pow_one] at u v
        have hi := Finset.mem_Icc.1 hi
        refine (integral_mono_ae (inv.1 i).1.abs u ?_).trans (v.trans ?_)
        · filter_upwards [hν.2.1] with P z
          have := Cell.SpatialOscillation.inside (n := N) (y := 0) (x := i) P (by omega)
            (by omega)
          rwa [z, sub_zero] at this
        · rw [Nat.cast_one, ← Real.sqrt_eq_rpow, mul_comm]
          exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _))
            (Real.sqrt_nonneg _)) I hI sub' f
      obtain ⟨b, b'⟩ := offered_near (μ := ξ) (r := N) (B := B) (fun i hi => by
        obtain ⟨u, v⟩ := walk_first w h2 i hi
        exact ⟨u, v.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))⟩)
        I hI sub' f
      refine ⟨a, b, ?_⟩
      have t : |(∫ P, offered I hI f P ∂ν) - ∫ P, offered I hI f P ∂ξ| ≤ W := by
        refine (abs_sub_le _ (I.sup' hI f) _).trans ?_
        rw [abs_sub_comm (I.sup' hI f)]
        simp only [W]; linarith
      have rN : (r:ℝ) ≤ N := by exact_mod_cast small.le
      have k : 1 ≤ (N:ℝ) ^ ρ * (r:ℝ) ^ (-ρ) := by
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow (by linarith) rN hρ.le
      have g : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
      calc _ ≤ W * 1 := by rw [mul_one]; exact t
        _ ≤ W * ((N:ℝ) ^ ρ * (r:ℝ) ^ (-ρ)) := mul_le_mul_of_nonneg_left k hW
        _ = W * (N:ℝ) ^ ρ * (r:ℝ) ^ (-ρ) := by ring
        _ ≤ C * (r:ℝ) ^ (-ρ) := mul_le_mul_of_nonneg_right (le_max_right _ _) pr
        _ ≤ C * Real.sqrt r * (r:ℝ) ^ (-ρ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le g) pr
  refine ⟨all, fun s A hs hA I hI near f => ?_⟩
  obtain ⟨r1, xr, num⟩ := sticky_numbers hc hq hρ (hs₁.trans hs) hA.1 ((scale S X s hs).2 A hA).1
  obtain ⟨a, b, d⟩ := all _ r1 I hI (fun i hi => by
    have t := abs_le.1 ((near i hi).trans xr)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have := t.1
      exact_mod_cast this
    · exact_mod_cast t.2) f
  refine ⟨a, b, d.trans ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left num hC.le).trans_eq ?_
  simp only [K']; ring

end TetrominoDeposition.Mix
