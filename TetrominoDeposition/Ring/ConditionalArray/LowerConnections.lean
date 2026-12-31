/-
Le Chen. The lower reward event on all pairs of representatives. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.RouteRisk
public import TetrominoDeposition.Ring.ConditionalArray.RouteWidth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- One event for all starting and terminal lifts in [0,2L], even if
the two chosen lifts are separated by an entire doubled period. -/
lemma connections (hm : MarkedClocks α P N M) (h : joinThree P N M L B v K p)
    (hr : firstRatios B t₀ a R) (hb : 0 < b)
    (hub : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hT : t₀ ≤ T) (hA : (B T)^2 = (L:ℝ))
    (hst : s ≤ t) (hs : T/2 ≤ (t:ℝ)-s) (hs' : (t:ℝ)-s ≤ T)
    {u : ℝ} (hu : 1 ≤ u) (ht : t₀ ≤ (2:ℝ)^j) (hk : K*u^p ≤ 2^j)
    (hg : 32*K*R*u^p ≤ ((2:ℝ)^j)^a) (hrat : 2*(R*(2*(2:ℝ)^j)^b)^2 ≤ 2^j)
    (hl : (2:ℝ)^j ≤ L) (ht' : 4^j ≤ T/2) :
    P.real {ω | ¬ across (sliceWord L (N ω) (M ω) s t)
      (v*((t:ℝ)-s) - 2^j * B T)} ≤ 12*K * (4^j * Real.exp (-u)) := by
  let S := (t:ℝ)-s
  let w := B (S/2^j)
  have hS : 4^j ≤ S := ht'.trans hs
  have h₀ : t₀ ≤ S/2^j := ht.trans ((le_div_iff₀ (by positivity)).mpr
    (by rw [← mul_pow]; norm_num; exact hS))
  have hs₀ : t₀ ≤ S := ht.trans ((pow_le_pow_left₀ zero_le_two
    (by norm_num : (2:ℝ) ≤ 4) j).trans hS)
  obtain ⟨hd,hw,_,hi,hcost⟩ := subdivision hr hK hp hu ht hk hg hs₀ hS
  obtain ⟨hcover,hstep⟩ := route_width hr hb hub hT hA hs hs' h₀ hl hrat
  have hmon : B S ≤ B T := hr.2.2.2.2.1 hs₀ hT hs'
  have hsize := (pow_le_pow_left₀ (hr.2.2.2.1 S hs₀).le hmon 2).trans_eq hA
  have hpos : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hinj : 2*(K*w^2*u^p) < (L:ℝ) := by
    change K*w^2*u^p + w^2 ≤ (B S)^2/16 at hi
    linarith only [hi,hsize,hpos,sq_nonneg w]
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    (route_risk hm h hK hst hu hd rfl hw hcover hinj hstep)
  intro ω bad good
  apply bad
  intro x y hx hy
  obtain ⟨q,V,path,hq⟩ := good x y hx hy
  refine ⟨q,V,path,le_trans ?_ hq⟩
  rw [mul_sub ((2:ℝ)^j),mul_left_comm ((2:ℝ)^j) v,mul_div_cancel₀ _ (by positivity)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hcost.trans hmon) (by positivity)) _

end TetrominoDeposition.Ring.Passages
