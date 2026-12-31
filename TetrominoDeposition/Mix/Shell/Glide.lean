/-
Le Chen. L:mix-nesting, a path of constant speed. The interval is divided at the ends of the
shells. The path stays through the short pieces, passes a point with a shift that does not
depend on the site, and moves with a constant speed through the long pieces. Its sites are
rounded from one line, so that the rounding does not add up. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Rescale
import TetrominoDeposition.Shells.Variables.SmallShift
import TetrominoDeposition.Shells.Variables.SumLower
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (AxisZ)
open Shells (History Layer ZeroOption RegularAxis IsLayer Endpoints time Cutting)
open Shells.Variables (Band Partition Passive toll toll_mono time_mono leaf_smaller instant
  point_action join_endpoints cost_join earlier)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S}
  {lam ε E T γ lo hi H θ P Q R w : ℝ} {Y : AxisZ} {o : ZeroOption} {a b : Layer}

/-- Φ changes at most by lam times the change of the distance. -/
lemma shape_move (X : Diagram S) {h : ℝ} (x y : ℝ) (hl : 0 ≤ lam) (hh : 0 ≤ h) :
    costShape X lam h y ≤ costShape X lam h x + lam * |y - x| := by
  refine shape_le X hl fun p hp => ?_
  have h1 := le_shape X x hh hp
  have h2 : p * (y - x) ≤ lam * |y - x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  linarith

/-- A stay through any piece of a shell that is not longer than θ costs at most P. -/
def ShortLeaf (X : Diagram S) (lo hi θ P R : ℝ) (Y : AxisZ) : Prop :=
  ∀ (I : Band) (c d : Layer), IsLayer none c → IsLayer none d → InShell X I c d →
    lo ≤ X.α * time c → X.α * time d ≤ hi → ageBetween X c d ≤ θ → ∀ x : ℤ, |(x:ℝ)| ≤ R →
      ∃ p, Endpoints Y none c d x x p ∧ historyCost X p ≤ P

/-- A move at a speed up to Q through any piece of a shell that is not shorter than θ costs at most
its shape, up to the factor 1 + ε and the error E toll². -/
def LongLeaf (X : Diagram S) (lam ε E T γ lo hi H θ Q R : ℝ) (Y : AxisZ) : Prop :=
  ∀ (I : Band) (c d : Layer), IsLayer none c → IsLayer none d → InShell X I c d →
    lo ≤ X.α * time c → X.α * time d ≤ hi → ageBetween X c d ≤ H → θ ≤ ageBetween X c d →
      ∀ x y : ℤ, |(x:ℝ)| ≤ R → |(y:ℝ) - x| ≤ Q * ageBetween X c d + 1 →
        ∃ p, Endpoints Y none c d x y p ∧ historyCost X p ≤
          (1 + ε) * costShape X lam (ageBetween X c d) ((y:ℝ) - x) +
            E * toll T γ (ageBetween X c d) ^ 2

/-- **A path of constant speed** along a division. J is the shift at the points, L the duration of
the long pieces and μ the number of all pieces. The path goes from x + [β] to x + J + [β + q L] for
every start x, every offset β and every speed q up to Q, where [·] is the nearest integer. -/
theorem glide (hY : RegularAxis Y) (hl : 0 ≤ lam) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hT : 0 < T)
    (hγ : 0 < γ) (hE : 0 ≤ E) (hθ : 0 ≤ θ) (hP : 2 * lam + 2 ≤ P)
    (short : ShortLeaf X lo hi θ P R Y) (long : LongLeaf X lam ε E T γ lo hi H θ Q R Y)
    (part : Partition T γ o a b w) (la : lo ≤ time a) (lb : time b ≤ hi)
    (hd : time b - time a ≤ H) :
    ∃ (J : ℤ) (L μ : ℝ), |(J:ℝ)| ≤ μ ∧ 0 ≤ L ∧ L ≤ time b - time a ∧
      time b - time a - θ * μ ≤ L ∧ μ * toll T γ 0 ≤ w ∧ 0 ≤ μ ∧
      ∀ (x : ℤ) (β q : ℝ), |q| ≤ Q →
        |(x:ℝ) + β| + |q| * (time b - time a) + μ + 1 ≤ R →
        ∃ p, Endpoints Y o (rescale (X.α:ℝ)⁻¹ a) (rescale (X.α:ℝ)⁻¹ b) (x + round β)
          (x + J + round (β + q * L)) p ∧
          historyCost X p ≤ (1 + ε) * (L * costShape X lam 1 q) + E * toll T γ H * w + P * μ := by
  have hc : Cutting Y := (Shells.cuttingPlanarity Y hY).1
  have hα := inv_pos.2 X.pos
  have back (t : ℝ) : (X.α:ℝ) * ((X.α:ℝ)⁻¹ * t) = t := mul_inv_cancel_left₀ X.pos.ne' t
  have len {d e : Layer} : ageBetween X (rescale (X.α:ℝ)⁻¹ d) (rescale (X.α:ℝ)⁻¹ e) =
      time e - time d := by
    rw [ageBetween, time_rescale, time_rescale, mul_sub, back, back]
  have near (x : ℤ) (β : ℝ) : |((x + round β : ℤ):ℝ)| ≤ |(x:ℝ) + β| + 1 / 2 := by
    have h1 := abs_sub_round β
    have h2 := abs_add_le ((x:ℝ) + β) (round β - β)
    rw [abs_sub_comm] at h1
    push_cast
    rw [show (x:ℝ) + β + (round β - β) = x + round β by ring] at h2
    linarith
  induction part with
  | @point a b ha hb hab ht =>
    obtain ⟨J, hJ, take⟩ := point_action hY hc (rescale_layer (X.α:ℝ)⁻¹ ha)
      (rescale_layer (X.α:ℝ)⁻¹ hb) (rescale_mono hα hab) (by rw [time_rescale, time_rescale, ht])
    have e0 : time b - time a = 0 := by linarith
    refine ⟨J, 0, 1, by exact_mod_cast hJ, le_rfl, e0.ge, by linarith, (one_mul _).le,
      zero_le_one, fun x β q hq hR => ?_⟩
    obtain ⟨p, hp⟩ := take (x + round β)
    refine ⟨p, ?_, ?_⟩
    · rw [mul_zero, add_zero, show x + J + round β = x + round β + J by ring]
      exact hp
    · have tt : time p.first = time p.last := by
        rw [hp.1.2.1, hp.1.2.2, time_rescale, time_rescale, ht]
      have h2 := (abs_le.1 (instant hp.1.1 tt
        (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0)).2).2
      have d0 : 0 ≤ X.d := Real.sqrt_nonneg _
      have d1 : X.d ≤ 1 := Real.sqrt_le_one.2 X.α.2.2
      have h3 := mul_le_mul_of_nonneg_left h2 d0
      have h4 : 0 ≤ E * toll T γ H * toll T γ 0 := by
        unfold Shells.Variables.toll
        positivity
      rw [cost_physical]
      linarith
  | @piece a b I ha hb pass lt first last =>
    have hab := (earlier lt).le
    have pas := rescale_passive hα pass
    have hab' := rescale_mono hα hab
    have ha' := (pas.sub le_rfl hab').layer (rescale_layer (X.α:ℝ)⁻¹ ha) none
    have hb' := (pas.sub hab' le_rfl).layer (rescale_layer (X.α:ℝ)⁻¹ hb) none
    have ins : InShell X I (rescale (X.α:ℝ)⁻¹ a) (rescale (X.α:ℝ)⁻¹ b) :=
      ⟨by rwa [time_rescale, back], by rwa [time_rescale, back], by
        rw [time_rescale, time_rescale]
        exact mul_lt_mul_of_pos_left lt hα⟩
    have la' : lo ≤ X.α * time (rescale (X.α:ℝ)⁻¹ a) := by rwa [time_rescale, back]
    have lb' : X.α * time (rescale (X.α:ℝ)⁻¹ b) ≤ hi := by rwa [time_rescale, back]
    have h0 : 0 < time b - time a := sub_pos.2 lt
    have tm := toll_mono hT hγ h0.le
    have tn : 0 ≤ toll T γ H * toll T γ (time b - time a) := by
      unfold Shells.Variables.toll
      positivity
    rcases le_total (time b - time a) θ with hs | hs
    · refine ⟨0, 0, 1, by simp, le_rfl, h0.le, by linarith, by rwa [one_mul], zero_le_one,
        fun x β q hq hR => ?_⟩
      have := mul_nonneg (abs_nonneg q) h0.le
      obtain ⟨p, hp, cp⟩ := short I _ _ ha' hb' ins la' lb' (by rwa [len]) (x + round β)
        ((near x β).trans (by linarith))
      refine ⟨p, ?_, ?_⟩
      · rw [mul_zero, add_zero, add_zero]
        exact pas.endpoints hp o
      · linarith [mul_nonneg hE tn]
    · refine ⟨0, time b - time a, 1, by simp, h0.le, le_rfl, by linarith, by rwa [one_mul],
        zero_le_one, fun x β q hq hR => ?_⟩
      set h := time b - time a with hh
      have m0 := mul_nonneg (abs_nonneg q) h0.le
      -- the displacement is that of the line up to one site
      have r1 : |(((x + 0 + round (β + q * h) : ℤ):ℝ) - ((x + round β : ℤ):ℝ)) - q * h| ≤ 1 := by
        have h1 := abs_sub_round β
        have h2 := abs_sub_round (β + q * h)
        push_cast
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      have r2 : |((x + 0 + round (β + q * h) : ℤ):ℝ) - ((x + round β : ℤ):ℝ)| ≤ Q * h + 1 := by
        have h1 := abs_sub_abs_le_abs_sub
          (((x + 0 + round (β + q * h) : ℤ):ℝ) - ((x + round β : ℤ):ℝ)) (q * h)
        rw [abs_mul q h, abs_of_pos h0] at h1
        linarith [mul_le_mul_of_nonneg_right hq h0.le]
      obtain ⟨p, hp, cp⟩ := long I _ _ ha' hb' ins la' lb' (by rwa [len]) (by rwa [len])
        (x + round β) (x + 0 + round (β + q * h)) ((near x β).trans (by linarith))
        (by rwa [len])
      rw [len] at cp
      refine ⟨p, pas.endpoints hp o, cp.trans ?_⟩
      have s1 := shape_move X (q * h) (((x + 0 + round (β + q * h) : ℤ):ℝ) -
        ((x + round β : ℤ):ℝ)) hl h0.le
      have s2 : costShape X lam h (q * h) = h * costShape X lam 1 q := by
        rw [shape_scale X lam _ h0, mul_div_cancel_right₀ _ h0.ne']
      rw [s2] at s1
      have s3 := mul_le_mul_of_nonneg_left r1 hl
      have s4 := mul_le_mul_of_nonneg_left (s1.trans (add_le_add_right (s3.trans_eq
        (mul_one lam)) _)) (show 0 ≤ 1 + ε by linarith)
      have s5 := leaf_smaller hγ hT hE hd
      have s6 := mul_le_mul_of_nonneg_right hε' hl
      linarith
  | @cut a b d u w l r il ir =>
    have t1 := time_mono l.bounds.2.2
    have t2 := time_mono r.bounds.2.2
    obtain ⟨J, L, μ, j1, j2, j3, j4, j5, j6, go⟩ := il la (t2.trans lb) (by linarith)
    obtain ⟨J', L', μ', k1, k2, k3, k4, k5, k6, go'⟩ := ir (la.trans t1) lb (by linarith)
    refine ⟨J + J', L + L', μ + μ', ?_, by linarith, by linarith, by linarith, by linarith,
      by linarith, fun x β q hq hR => ?_⟩
    · push_cast
      exact (abs_add_le _ _).trans (add_le_add j1 k1)
    have q0 := abs_nonneg q
    have n1 := mul_nonneg q0 (sub_nonneg.2 t1)
    have n2 := mul_nonneg q0 (sub_nonneg.2 t2)
    obtain ⟨p, hp, cp⟩ := go x β q hq (by linarith)
    obtain ⟨p', hp', cp'⟩ := go' (x + J) (β + q * L) q hq (by
      have h1 := abs_add_le ((x:ℝ) + β) (J + q * L)
      have h2 := abs_add_le (J:ℝ) (q * L)
      rw [abs_mul, abs_of_nonneg j2] at h2
      have h3 := mul_le_mul_of_nonneg_left j3 q0
      push_cast
      rw [show (x:ℝ) + J + (β + q * L) = x + β + (J + q * L) by ring]
      linarith)
    refine ⟨p.join p', ?_, ?_⟩
    · have := join_endpoints hc hp hp'
      rwa [show β + q * L + q * L' = β + q * (L + L') by ring,
        show x + J + J' = x + (J + J') by ring] at this
    · have e : historyCost X (p.join p') = historyCost X p + historyCost X p' := by
        simp only [cost_physical]
        rw [cost_join _ (hp.1.2.2.trans hp'.1.2.1.symm), mul_add]
      rw [e]
      linarith

end TetrominoDeposition.Mix.Shell
