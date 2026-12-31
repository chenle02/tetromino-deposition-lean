/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(TrialTail, FiniteBound, GridBounds, Paid).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Tally
public import TetrominoDeposition.Sh.UprightDiameter.Visits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

universe u

namespace Window

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

abbrev size (F : Window) : ℝ := 8*(F.m:ℝ)*F.R/F.W

lemma Ready.size_le (hF : F.Ready) : (F.tests.card:ℝ) ≤ F.size :=
  trials_card F.m hF.W_pos hF.wide

lemma Ready.size_pos (hF : F.Ready) : 0 < F.size := by
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hR := (mul_pos zero_lt_two hF.W_pos).trans_le hF.wide
  exact div_pos (mul_pos (mul_pos (by norm_num) hm) hR) hF.W_pos

lemma Ready.trial_tail (hF : F.Ready) (hN : 0 < N) (hd : 2*d < (N:ℝ))
    (j : ℤ) (E : ℕ × ℤ → Set AxisZ)
    (he : ∀ i, MeasurableSet (E i))
    (hl : ∀ i, (F.region d j i).Local (fun X => X ∈ E i))
    {t : ℝ} (ht : 0 < t) :
    D.μ.real {X | t ≤ ∑ i ∈ F.tests, centered D.μ (E i) X} ≤
      N * Real.exp (-(t^2/(2*N^2*F.size))) := by
  refine concentration D.clocks F.tests (F.region d j) E N (colourTrial N hN) hN
    (fun i _ => lt_add_of_pos_right _ hF.duration) (fun i _ => he i)
    (fun i _ => hl i) ?_ ht hF.size_pos hF.size_le
  exact fun _ _ _ _ hne he => trial_apart hF.W_pos hF.duration hd hN hne he

end Window

end

section

universe u

namespace Window

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def deviation (F : Window) (N : ℕ) (t : ℝ) : ℝ :=
  N * Real.exp (-(t^2/(2*N^2*F.size)))

lemma finite_bound (hF : F.Ready) (htest : Tests D F d p)
    (hd : 2*d*F.W ≤ F.R) (hp : 0 < p) (hN : 0 < N) (hsep : 2*d < (N:ℝ))
    {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ)
    (hstart : ∀ X q y, Offered (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    {t : ℝ} (ht : 0 < t) :
    let b := D.law.real (bad D F (l.price r))
    D.law.real {ω | F.failure l r floor (D.read ω)} ≤
      b + (t*(10 + (F.boxes.card:ℝ)*b) +
        (F.boxes.card:ℝ)*F.tests.card*F.deviation N t)/(p*F.m/2) := by
  have hy (j : ℤ) : ∃ Y, Reads (F.leads (l.price r) floor j) Y := sees_leads
  have hv (j : ℤ) (i : ℕ × ℤ) : ∃ V, Reads (F.bridge (l.price r) floor j i) V := sees_bridge
  choose Y hY using hy
  choose V hV using hv
  choose E hE hlocal hin hprob using htest
  refine D.tally F.tests F.boxes Y V E _ _ hF.one hp ht (fun j _ => (hY j).1)
    (fun j _ i _ => (hV j i).1) (fun j _ i _ => (hE j i).1) ?_ ?_ ?_ ?_
  · exact fun j _ i hi => Ready.compare D hF hd hi (hY j) (hV j i) (hE j i)
      (hlocal j i) (hin j i) (hprob j i)
  · exact fun j _ => Ready.trial_tail D hF hN hsep j (E j) (fun i => (hE j i).1)
      (hlocal j) ht
  · filter_upwards [D.support] with ω hω hb
    obtain ⟨L,hl,hh⟩ := lead_visits hF hω.2 (good D hb).1 floor
    exact ⟨L,hl,fun j hj hy' => hh _ hj (((hY j).2 _ hω.1).mp hy')⟩
  · filter_upwards [D.support] with ω hω hb he
    obtain ⟨hc,hu⟩ := good D hb
    obtain ⟨j,hj,hn,L,hl,hm,hh⟩ :=
      fail_visits hF (D.cut _ hω.1) hu hc (hstart _) he
    exact ⟨j,hj,mt ((hY j).2 _ hω.1).mp hn,L,hl,hm,
      fun i hi => ((hV j i).2 _ hω.1).mpr (hh _ hi)⟩

end Window

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

lemma Window.Ready.grid_bounds (hF : F.Ready) (hM : 3 ≤ M) (hJ : 1 ≤ J)
    (hg : F.G = M^(J+4)) (ht : F.size ≤ M^2) :
    (F.tests.card:ℝ) ≤ M^(budget J) ∧ (F.boxes.card:ℝ) ≤ M^(budget J) := by
  have hM' : 1 ≤ M := by linarith only [hM]
  have hM₀ := zero_lt_one.trans_le hM'
  constructor
  · refine hF.size_le.trans (ht.trans ?_)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM' (budget_ge hJ)
  · refine (grid_card hF.G_ge).trans ?_
    rw [hg]
    refine (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hM₀.le _)).trans_eq ?_
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM₀]
    unfold budget
    congr 1
    ring

lemma Window.Ready.deviation_le (hF : F.Ready) (hN : 0 < N)
    {x y ε : ℝ} (ht : y*F.size ≤ x^2)
    (hh : ∀ z : ℝ, y ≤ 2*(N:ℝ)^2*z → (N:ℝ)*Real.exp (-z) ≤ ε) :
    F.deviation N x ≤ ε := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hp := mul_pos zero_lt_two (pow_pos hn 2)
  refine hh _ ?_
  rw [mul_comm (2*(N:ℝ)^2) F.size,← div_div, mul_div_cancel₀ _ hp.ne']
  exact (le_div_iff₀ hF.size_pos).mpr ht

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

/-- All exceptions are paid for at the same power. -/
structure Allow (M J d e : ℝ) (N : ℕ) : Prop where
  base : 3 ≤ M
  bins : ∀ y : ℝ, M^(d/6) ≤ 2*y → Real.exp (-y) ≤ M^(-loss J)
  deviation : ∀ y : ℝ, M^e ≤ 2*(N:ℝ)^2*y → (N:ℝ)*Real.exp (-y) ≤ M^(-loss J)

lemma allow_eventually {e : ℝ} (hJ : 1 ≤ J) (hd : 0 < d) (he : 0 < e) (hN : 0 < N) :
    ∀ᶠ M : ℝ in atTop, Allow M J d e N := by
  have hn := mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr hN : (0:ℝ) < N) 2)
  filter_upwards [eventually_ge_atTop (3:ℝ),
    exp_allowance (div_pos hd (by norm_num : (0:ℝ) < 6)) (loss_ge hJ) zero_lt_two 1,
    exp_allowance he (loss_ge hJ) hn N] with M hM hb ht
  exact ⟨hM,fun y h => (one_mul _).symm.le.trans (hb y h),ht⟩

lemma Window.paid (hF : F.Ready) (hJ : 1 ≤ J) (hN : 0 < N)
    {e : ℝ} (he : 0 < e) (he' : e < 1) (ha : Allow M J d e N) (hp : 0 < p)
    (hgrid : F.G = M^(J+4)) (hm : M^(d/6)/2 ≤ (F.m:ℝ))
    (hc : F.size ≤ M^2) (ht : M^e*F.size ≤ (F.m*M^(-e))^2)
    {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ M^(-loss J) + (F.boxes.card:ℝ)*Real.exp (-(F.m:ℝ))) :
    b + (F.m*M^(-e)*(10 + (F.boxes.card:ℝ)*b) +
      (F.boxes.card:ℝ)*F.tests.card*F.deviation N (F.m*M^(-e)))/(p*F.m/2) ≤
      (1+24/p)*M^(-e) := by
  have hM : 1 ≤ M := by linarith only [ha.base]
  have hM₀ := zero_lt_one.trans_le hM
  obtain ⟨hi,hj⟩ := hF.grid_bounds ha.base hJ hgrid hc
  have hq := Real.one_le_rpow hM (zero_le_two.trans (budget_ge hJ))
  have hmx : 1 ≤ (F.m:ℝ) := by exact_mod_cast hF.one
  refine tally_rate hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmx hq
    (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr he.le))
    hp (Real.rpow_nonneg hM₀.le _) hi hj (hF.deviation_le hN ht ha.deviation)
    (hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.bins _ ?_)
      (Nat.cast_nonneg _)))) (budget_loss ha.base he' J)
  linarith only [hm]

end

end TetrominoDeposition.Sh.Upright.Priced.Core
