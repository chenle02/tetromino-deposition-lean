/-
Le Chen. L:mix-a52 with constants common to all fractions, unit C10 of plan (c). The rare
event at one cut: tests, panels and ordinary near maximizers. Ported from `Shells/Diameter`
(the modules `Compare`, `Supply`, `Bad`, `TrialTail`, `FiniteBound`, `GridBounds` and `Paid`)
with the units of space and of cost apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Spread.Visit
public import TetrominoDeposition.Shells.Diameter.Paid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Cell (AxisZ)
open Shells Shells.Diameter
open Shells.Variables (Scales)

universe u

section

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def region (F : Frame) (d : ℝ) (j : ℤ) :=
  trialRegion F.u F.t F.W d (j*F.R)

def success (F : Frame) (d : ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Gain F.S F.v (F.u+i.1*F.t) F.t (j*F.R+i.2*F.W) (F.K+4) (F.K+5) d

lemma Ready.duration (hF : F.Ready) : 0 < F.t :=
  hF.s_pos.trans_le hF.t_ge

lemma Ready.increasing (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (hcut : ∀ X, RegularAxis X → Cutting X) :
    (F.region d j i).Increasing (Y ∪ V) := by
  intro X X' hX hX' t ht z hz hquiet hnew hh
  obtain ⟨h₁,h₂⟩ := trial_inside (u := F.u) (z := j*F.R) hF.W_pos hF.duration hd hi
  have ht' := h₁ (Ioo_subset_Icc_self ht)
  have hz' := h₂ hz
  rcases hh with hh|hh
  · exact .inl ((hy.2 _ hX').mpr (Leads.persist ((hy.2 _ hX).mp hh)
      (hcut _ hX) (hcut _ hX') ht' hz' hquiet hnew))
  · exact .inr ((hv.2 _ hX').mpr (Bridge.persist ((hv.2 _ hX).mp hh) ht' hz' ht hnew))

lemma Ready.compare (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (he : Reads (F.success d j i) E)
    (hl : (F.region d j i).Local (fun X => X ∈ E))
    (hin : (F.region d j i).Increasing E) (hp : p ≤ D.μ.real E) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  refine D.ramp (R := F.region d j i) (lt_add_of_pos_right _ hF.duration)
    (site_finite _ _) he.1 hy.1 hv.1 hl hin (hF.increasing hd hi hy hv D.cut) hp ?_
  intro X hX hE hV
  exact (hy.2 _ hX).mpr
    (bridge_leads (D.cut X hX) ((hv.2 X hX).mp hV) ((he.2 X hX).mp hE))

end Frame

end

section

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- The two uses of line estimates at panel length t.
The constants are uniform over all the frames of that length. -/
def Tests (D : Data Ω) (F : Frame) (d p : ℝ) : Prop :=
  ∀ j, ∀ i ∈ F.tests, ∃ E, Reads (F.success d j i) E ∧
    (F.region d j i).Local (fun X => X ∈ E) ∧
    (F.region d j i).Increasing E ∧ p ≤ D.μ.real E

def Rare (D : Data Ω) (F : Frame) (C : ℝ) : Prop :=
  D.law.real {ω | ¬ F.usable (D.read ω)} ≤
    C * F.boxes.card * Real.exp (-(F.m:ℝ))

end Frame

end

section

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- Only the ordinary control and the panel estimate enter the bad event. -/
def bad (D : Data Ω) (F : Frame) (f : Price) : Set Ω :=
  {ω | ¬ F.controlled f (D.read ω)} ∪ {ω | ¬ F.usable (D.read ω)}

lemma bad_le {C : ℝ} (hr : Rare D F C) {δ : ℝ}
    (hc : D.law.real {ω | ∃ q, Contender (slab F.a F.T (D.read ω)) f (F.S.B F.s) q ∧
        ¬ RangeCost F.S F.v F.s F.L q} ≤ δ) :
    D.law.real (bad D F f) ≤ δ + C * F.boxes.card * Real.exp (-(F.m:ℝ)) := by
  refine (measureReal_union_le _ _).trans (add_le_add (le_trans ?_ hc) hr)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  change ¬ F.controlled f (D.read ω) at h
  obtain ⟨q,hq⟩ := not_forall.mp h
  exact ⟨q,not_imp.mp hq⟩

lemma good {ω : Ω} (h : ω ∉ bad D F f) :
    F.controlled f (D.read ω) ∧ F.usable (D.read ω) :=
  ⟨of_not_not (fun hn => h (.inl hn)),of_not_not (fun hn => h (.inr hn))⟩

end Frame

end

section

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

abbrev size (F : Frame) : ℝ := 8*(F.m:ℝ)*F.R/F.W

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

end Frame

end

section

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def deviation (F : Frame) (N : ℕ) (t : ℝ) : ℝ :=
  N * Real.exp (-(t^2/(2*N^2*F.size)))

lemma finite_bound (hF : F.Ready) (htest : Tests D F d p)
    (hd : 2*d*F.W ≤ F.R) (hp : 0 < p) (hN : 0 < N) (hsep : 2*d < (N:ℝ))
    {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ)
    (hstart : ∀ X q y, Scores (slab F.a F.T X) (l.price r) q y →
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
  have he (j : ℤ) (i : ℕ × ℤ) : ∃ E, MeasurableSet E ∧
      (F.region d j i).Local (fun X => X ∈ E) ∧ (i ∈ F.tests → Reads (F.success d j i) E ∧
        (F.region d j i).Increasing E ∧ p ≤ D.μ.real E) := by
    by_cases hi : i ∈ F.tests
    · obtain ⟨E,h₁,h₂,h₃,h₄⟩ := htest j i hi
      exact ⟨E,h₁.1,h₂,fun _ => ⟨h₁,h₃,h₄⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun _ _ _ _ _ => rfl,fun h => (hi h).elim⟩
  choose E hE hlocal hgain using he
  refine D.tally F.tests F.boxes Y V E _ _ hF.one hp ht (fun j _ => (hY j).1)
    (fun j _ i _ => (hV j i).1) (fun j _ i _ => hE j i) ?_ ?_ ?_ ?_
  · exact fun j _ i hi => Ready.compare D hF hd hi (hY j) (hV j i) (hgain j i hi).1
      (hlocal j i) (hgain j i hi).2.1 (hgain j i hi).2.2
  · exact fun j _ => Ready.trial_tail D hF hN hsep j (E j) (hE j)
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

end Frame

end

section

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

lemma Frame.Ready.grid_bounds (hF : F.Ready) (hM : 3 ≤ M) (hJ : 1 ≤ J)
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

lemma Frame.Ready.deviation_le (hF : F.Ready) (hN : 0 < N)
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

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

/-- All exceptions are paid for at the same power. -/
structure Allow (M J d e C : ℝ) (N : ℕ) : Prop where
  base : 3 ≤ M
  bins : ∀ y : ℝ, M^(d/6) ≤ 2*y → C*Real.exp (-y) ≤ M^(-loss J)
  deviation : ∀ y : ℝ, M^e ≤ 2*(N:ℝ)^2*y → (N:ℝ)*Real.exp (-y) ≤ M^(-loss J)

lemma allow_eventually {e : ℝ} (C : ℝ) (hJ : 1 ≤ J) (hd : 0 < d) (he : 0 < e) (hN : 0 < N) :
    ∀ᶠ M : ℝ in atTop, Allow M J d e C N := by
  have hn := mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr hN : (0:ℝ) < N) 2)
  filter_upwards [eventually_ge_atTop (3:ℝ),
    exp_allowance (div_pos hd (by norm_num : (0:ℝ) < 6)) (loss_ge hJ) zero_lt_two C,
    exp_allowance he (loss_ge hJ) hn N] with M hM hb ht
  exact ⟨hM,hb,ht⟩

lemma Frame.paid (hF : F.Ready) (hJ : 1 ≤ J) (hN : 0 < N)
    {e : ℝ} (he : 0 < e) (he' : e < 1) {C : ℝ} (ha : Allow M J d e C N) (hp : 0 < p)
    (hgrid : F.G = M^(J+4)) (hm : M^(d/6)/2 ≤ (F.m:ℝ))
    (hc : F.size ≤ M^2) (ht : M^e*F.size ≤ (F.m*M^(-e))^2)
    {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ M^(-loss J) + C*F.boxes.card*Real.exp (-(F.m:ℝ))) :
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
    ((hb'.trans_eq (by rw [mul_comm C,mul_assoc])).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ha.bins _ ?_)
      (Nat.cast_nonneg _)))) (budget_loss ha.base he' J)
  linarith only [hm]

end

end TetrominoDeposition.Mix.Spread
