/- Le Chen. III.3, Chapter 20. Adapted from Shells.Costs.Steep (fixed-scale replacement for
the free-end input) for the anchor reward and one pair of clock laws. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Links

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.Crossing.Slab
open Shells
open Cell (AxisZ)
open Variables (Scales kappa Shape)
open Refill (cost)
open Costs (le_before)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- The depth of an ordinary square path counts all the decisions, including moves. -/
lemma depth {X : AxisZ} {q : History} (hq : q.Valid X none) :
    |(q.displacement : ℝ)| ≤ Anchor.pay q := by
  have hz := Variables.list_bound (L := q.steps) (fun d hd => (hq.2.2.2.2.1 d hd).1)
    q.start (q.steps.takeWhile (fun d => decide (d.post ≤ q.last))).length
  have h : |q.displacement| ≤ (q.steps.length : ℤ) := hz.1
  unfold Anchor.pay
  exact_mod_cast h

/-- Control the used-ring count on the fixed final scale. Enlarge the time
interval to absorb the tail parameter and apply the zero-tilt input there.
The constant may depend on r. -/
theorem depth_tail (h : Dual.Standing S v) (hT : TiltAt P f S v)
    (reg : ∀ᵐ w ∂P, RegularAxis (f w)) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∃ G : ℝ, 0 < G ∧
      ∀ K a z y : ℝ, 1 ≤ K → 0 ≤ y →
        P.real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
          |(q.start:ℝ)-z| ≤ 1*K*S.W r →
          Anchor.pay q ≤ G*(K+y) ∧ -cost (v 0) q ≤ G*(K+y)} ≤ G*Real.exp (-y) := by
  obtain ⟨C,c,K₀,r₁,hC,hc,ht⟩ := hT 1 1 1 one_pos one_pos one_pos
  let A := max 2 (max K₀ (1/c))
  have hA : 2 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := by linarith
  refine ⟨max S.t₀ r₁,le_max_left _ _,fun r hr => ?_⟩
  have hr₀ := h.t₀_pos.trans_le ((le_max_left _ _).trans hr)
  have hB := h.B_pos hr₀
  let G := A * (S.B r + 2 * |v 0| * r)
  have hG : 0 < G := by positivity
  refine ⟨max C G,by positivity,fun K a z y hK hy => ?_⟩
  let R := A * (K+y)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hRA : A ≤ R := le_mul_of_one_le_right hA₀.le (by linarith)
  have hKR : K < R := by
    have := mul_le_mul_of_nonneg_right hA (show 0 ≤ K+y by positivity)
    dsimp only [R]; linarith only [this,hK₀,hy]
  have hM : K₀ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRA
  have htail : y ≤ c*R := by
    have hcA : 1/c ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have hca := (div_le_iff₀ hc).mp hcA
    have := mul_le_mul_of_nonneg_right hca (show 0 ≤ K+y by positivity)
    dsimp only [R]; linarith only [this,hK₀]
  have htest := ht R r a z 0 hM ((le_max_right _ _).trans hr) (by norm_num)
  have hx := Real.exp_le_exp.mpr (neg_le_neg htail)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (htest.trans (mul_le_mul (le_max_left _ _) hx (Real.exp_pos _).le (by positivity)))
  filter_upwards [reg] with w hw hbad ok
  refine hbad fun q hq hz => ?_
  have hδ := mul_lt_mul_of_pos_right hKR hr₀
  obtain ⟨o,ho,he,-,hcst⟩ := prolong hw (a := before a) (b := before (a+K*r))
    (c := before a) (d := before (a+R*r)) (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
    le_rfl (le_before (t := a+R*r) (show a+K*r < a+R*r by linarith only [hδ])) hq (v 0)
  have hs : |(o.start:ℝ)-z| ≤ 1*R*S.B r^2 := by
    rw [he]
    exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKR.le zero_le_one)
      (sq_nonneg _))
  have hn := ok (before a) (before (a+R*r)) o (.inl rfl) (.inl rfl) rfl rfl ho hs
  simp only [kappa,zero_div,zero_mul,zero_sub,sub_self,mul_zero,zero_add,one_mul] at hn
  change cost (v 0) o ≤ cost (v 0) q+|v 0| * ((a-a)+(a+R*r-(a+K*r))) at hcst
  change q.Across (f w) none (before a) (before (a+K*r)) at hq
  have hq' : cost (v 0) q = v 0*(K*r) - Anchor.pay q := by
    rw [cost,History.duration,hq.2.1,hq.2.2]
    change v 0 * (a+K*r-a) - _ = _
    ring
  have h₁ := mul_le_mul_of_nonneg_left hδ.le (abs_nonneg (v 0))
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (v 0)) (mul_pos hK₀ hr₀).le
  have h₃ := mul_nonneg (abs_nonneg (v 0)) (mul_pos hK₀ hr₀).le
  have h₄ : G*(K+y) = R * (S.B r + 2 * |v 0| * r) := by dsimp only [G,R]; ring
  have h₅ := mul_le_mul_of_nonneg_right (le_max_right C G) (show 0 ≤ K+y by positivity)
  constructor <;> linarith only [hn,hcst,hq',h₁,h₂,h₃,h₄,h₅]

/-- Reserve one extra slope to pay for summing over bins when only
the far endpoint is specified. -/
theorem depth_slope (h : Dual.Standing S v) (hT : TiltAt P f S v)
    (reg : ∀ᵐ w ∂P, RegularAxis (f w)) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ K a z y : ℝ, 1 ≤ K → 0 ≤ y →
        P.real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
          |(q.start:ℝ)-z| ≤ 1*K*S.W r →
          P₀*|(q.displacement:ℝ)|/S.W r-cost (v 0) q/S.B r ≤
            C*(K+y)-|(q.displacement:ℝ)|/S.W r} ≤ C*Real.exp (-y) := by
  obtain ⟨r₀,hr₀,hl⟩ := depth_tail h hT reg
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨G,hG,hg⟩ := hl r hr
  have hB := h.B_pos (h.t₀_pos.trans_le (hr₀.trans hr))
  have hW : 0 < S.W r := sq_pos_of_pos hB
  let C := (P₀+1)*G/S.W r+G/S.B r
  refine ⟨max G C,by positivity,fun K a z y hK hy => ?_⟩
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((hg K a z y hK hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  intro w hw hn
  refine hw fun q hq hz => ?_
  obtain ⟨hp,hc⟩ := hn q hq hz
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((depth hq.1).trans hp) (show 0 ≤ P₀+1 by positivity)) hW.le
  have ht' := div_le_div_of_nonneg_right hc hB.le
  have hu := mul_le_mul_of_nonneg_right (le_max_right G C) (show 0 ≤ K+y by linarith)
  have he : C*(K+y) = (P₀+1)*(G*(K+y))/S.W r + G*(K+y)/S.B r := by dsimp only [C]; ring
  have hadd : (P₀+1)*|(q.displacement:ℝ)|/S.W r =
      P₀*|(q.displacement:ℝ)|/S.W r + |(q.displacement:ℝ)|/S.W r := by ring
  rw [hadd] at ht
  rw [neg_div] at ht'
  linarith only [ht,ht',hu,he]

end TetrominoDeposition.Sh.Crossing.Slab
