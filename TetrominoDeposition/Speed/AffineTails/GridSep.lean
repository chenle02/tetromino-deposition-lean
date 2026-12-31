/-
Le Chen. Unit (iii) AffineTails: integer floor shift `floor (nu * t)`, concrete
uniform grid `GridOf` and `candOn` horizon/grid successor facts, monotonicity of
`wideAnchors` and `ringTimesOn`, ring-time separation transfer, and `.input`
score-depth monotonicity giving a fixed window displacement bound from a fixed
input site.
-/

module

public import TetrominoDeposition.Speed.AffineTails.StopTailBounds
public import TetrominoDeposition.Speed.AffineTails.GridChain
public import TetrominoDeposition.Speed.AffineTails.RingGap
public import TetrominoDeposition.Speed.AffineTails.StopWinBasic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def shAtFloor (ν : ℝ) (t : Time) : ℤ := ⌊ν * (t : ℝ)⌋

lemma shAtFloor_abs (ν : ℝ) (t : Time) : |(shAtFloor ν t : ℝ) - ν * (t : ℝ)| ≤ 1 := by
  rw [shAtFloor, abs_le]
  have h1 := Int.floor_le (ν * (t : ℝ))
  have h2 := Int.lt_floor_add_one (ν * (t : ℝ))
  constructor <;> linarith

lemma shAtFloor_mem_Icc (ν : ℝ) {t s : Time} (hts : t ≤ s) :
    shAtFloor ν t ∈
      Finset.Icc (-(Int.ceil (|ν| * (s : ℝ))) - 2) (Int.ceil (|ν| * (s : ℝ)) + 2) := by
  have htsR : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hvt : |ν * (t : ℝ)| ≤ |ν| * (s : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left htsR (abs_nonneg ν)
  have hceil : |ν| * (s : ℝ) ≤ ((Int.ceil (|ν| * (s : ℝ)) : ℤ) : ℝ) := Int.le_ceil _
  have hsh := shAtFloor_abs ν t
  rw [abs_le] at hvt hsh
  rw [Finset.mem_Icc]
  have h1 : ((- (Int.ceil (|ν| * (s : ℝ))) - 2 : ℤ) : ℝ) ≤ ((shAtFloor ν t : ℤ) : ℝ) := by
    push_cast
    linarith [hvt.1, hsh.1]
  have h2 : ((shAtFloor ν t : ℤ) : ℝ) ≤ (((Int.ceil (|ν| * (s : ℝ))) + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [hvt.2, hsh.2]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

def GridOf (st : Time) (G : ℕ) : Finset Time :=
  (Finset.range (G + 1)).image (fun k : ℕ => (k : Time) * st)

lemma grid_mem_of_le {st : Time} {G k : ℕ} (hk : k ≤ G) : (k : Time) * st ∈ GridOf st G := by
  apply Finset.mem_image.mpr
  exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

lemma candOn_hor_of_mem {T : ℝ} {κ L : ℕ} {Grid : Finset Time} {t q : Time}
    (hq : q ∈ candOn T κ L Grid t) :
    (t : ℝ) ≤ T ∧ (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T := by
  unfold candOn at hq
  split_ifs at hq with hcond
  · exact ⟨hcond.2, hcond.1⟩
  · simp at hq

lemma horizon_safe_of_le {T : ℝ} {κ L : ℕ} {c t : Time}
    (hct : c ≤ t) (ht : (t : ℝ) ≤ T ∧ (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T) :
    (c : ℝ) ≤ T ∧ (c : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T := by
  have hctR : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hct
  have hk0 : (0 : ℝ) ≤ (κ : ℝ) * (L : ℝ) := by positivity
  constructor <;> nlinarith [ht.1, ht.2]

lemma hgrid_next_candOn {T : ℝ} {κ L : ℕ} {st : Time} {G : ℕ} {t : Time} {δ : ℝ}
    (hst : (st : ℝ) = δ) (hδ : 0 < δ) (htT : (t : ℝ) ≤ T)
    (hthor : (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T)
    (hG : (t : ℝ) / δ ≤ (G : ℝ)) :
    ∀ x : ℝ, 0 ≤ x → x + δ ≤ (t : ℝ) →
      ∃ g : Time, g ∈ candOn T κ L (GridOf st G) t ∧ x < (g : ℝ) ∧ (g : ℝ) ≤ x + δ := by
  intro x hx0 hxδ
  set k : ℕ := ⌊x / δ⌋₊ + 1 with hk_def
  have hxdiv0 : 0 ≤ x / δ := div_nonneg hx0 hδ.le
  have hfl : (⌊x / δ⌋₊ : ℝ) ≤ x / δ := Nat.floor_le hxdiv0
  have hfl' : x / δ < (⌊x / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / δ)
  have hkR : (k : ℝ) = (⌊x / δ⌋₊ : ℝ) + 1 := by rw [hk_def, Nat.cast_add, Nat.cast_one]
  have hdivmul : (x / δ) * δ = x := div_mul_cancel₀ x (ne_of_gt hδ)
  have hk1 : x < (k : ℝ) * δ := by
    have hmul := mul_lt_mul_of_pos_right hfl' hδ
    nlinarith
  have hk2 : (k : ℝ) * δ ≤ x + δ := by
    have hmul := mul_le_mul_of_nonneg_right hfl hδ.le
    nlinarith
  have hktR : (k : ℝ) * δ ≤ (t : ℝ) := le_trans hk2 hxδ
  have hkG' : (k : ℝ) ≤ (t : ℝ) / δ := (le_div_iff₀ hδ).mpr hktR
  have hkG : k ≤ G := by
    have h1 : (k : ℝ) ≤ (G : ℝ) := le_trans hkG' hG
    exact_mod_cast h1
  have hgR : (((k : Time) * st : Time) : ℝ) = (k : ℝ) * δ := by
    simp [hst]
  refine ⟨(k : Time) * st, ?_, ?_, ?_⟩
  · rw [candOn_eq_filter ⟨hthor, htT⟩]
    apply Finset.mem_filter.mpr
    refine ⟨grid_mem_of_le hkG, ?_⟩
    apply (NNReal.coe_le_coe).mp
    rw [hgR]
    exact hktR
  · rw [hgR]; exact hk1
  · rw [hgR]; exact hk2

lemma wideAnchors_mono_time {n : Counts} (he : exactDepth n) {t s : Time} (hts : t ≤ s)
    {J : Finset ℤ} : wideAnchors n t J ⊆ wideAnchors n s J := by
  intro a ha
  rw [wideAnchors, Finset.mem_biUnion] at ha ⊢
  obtain ⟨y, hyJ, hay⟩ := ha
  refine ⟨y, hyJ, ?_⟩
  rw [Finset.mem_Icc] at hay ⊢
  have hsd := scoreDepth_le_of_time_le he (y := y) hts
  have hsdZ : (scoreDepth n y (initialWindow t) .output : ℤ) ≤
      scoreDepth n y (initialWindow s) .output := by exact_mod_cast hsd
  omega

lemma ringTimesOn_mono {n : Counts} {t1 t2 : Time} {A1 A2 : Finset ℤ}
    (ht : t1 ≤ t2) (hA : A1 ⊆ A2) :
    ringTimesOn n t1 A1 ⊆ ringTimesOn n t2 A2 := by
  intro r hr
  unfold ringTimesOn at hr ⊢
  obtain ⟨tv, htv, hrfl⟩ := hr
  exact ⟨tv, ⟨le_trans htv.1 ht, by
    obtain ⟨a₀, ha1, hring⟩ := htv.2
    exact ⟨a₀, hA ha1, hring⟩⟩, hrfl⟩

lemma ring_honly_of_subset_sep {n : Counts} {S_hor : Time} {A : Finset ℤ} {F : Finset ℝ}
    {δ x1 x2 : ℝ}
    (hsub : ∀ r ∈ ringTimesOn n S_hor A, r ∈ F)
    (hsep : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ ≠ r₂ → δ ≤ |r₁ - r₂|)
    (hlen : x2 - x1 < δ) :
    ∀ r₁ ∈ ringTimesOn n S_hor A, ∀ r₂ ∈ ringTimesOn n S_hor A,
      r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ h1 h2
  have hr1F := hsub r₁ hr₁
  have hr2F := hsub r₂ hr₂
  by_contra hne
  have hsep' := hsep r₁ hr1F r₂ hr2F hne
  have habs : |r₁ - r₂| ≤ x2 - x1 := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

lemma scoreDepth_input_mono_right {n : Counts} (he : exactDepth n) {x : ℤ}
    {a c s : Time} (hac : a ≤ c) (hcs : c ≤ s) :
    scoreDepth n x (⟨(a, c), hac⟩ : Window) .input ≤
      scoreDepth n x (⟨(a, s), le_trans hac hcs⟩ : Window) .input := by
  have hspec_c := he .input outputs inputs a c hac x
    (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input)
  have hspec_s := he .input outputs inputs a s (le_trans hac hcs) x
    (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input)
  have hc_mem : (seek .input n outputs inputs a c x)
      (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input) := by
    apply hspec_c.mpr
    show scoreDepth n x (⟨(a, c), hac⟩ : Window) .input ≤
      scoreDepth n x (⟨(a, c), hac⟩ : Window) .input
    exact le_rfl
  have ha_mem : ahead n c outputs inputs
      (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input) x a := hc_mem
  have ha_w := ahead_widen ha_mem (le_refl a) hcs
  have hs_mem : (seek .input n outputs inputs a s x)
      (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input) := ha_w
  exact hspec_s.mp hs_mem

lemma passage_input_disp_le {n : Counts} {b : Marks} {x z q : ℤ} {a c s : Time}
    (hn : good n) (he : exactDepth n) (hac : a ≤ c) (hcs : c ≤ s)
    (hpass : passage n b a c x z = (↑q : WithBot ℤ)) :
    |z - x| ≤ 4 * (scoreDepth n x (⟨(a, s), le_trans hac hcs⟩ : Window) .input : ℤ) := by
  have hmem : (z - x, q) ∈ choices n b x (⟨(a, c), hac⟩ : Window) .input := by
    simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
    have heq : x + (z - x) = z := by ring
    rw [heq]
    exact hpass
  have hbc := (bound_choice hn he hmem).1
  have hsd := scoreDepth_input_mono_right (x := x) he hac hcs
  have hsdZ : (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input : ℤ) ≤
      scoreDepth n x (⟨(a, s), le_trans hac hcs⟩ : Window) .input := by exact_mod_cast hsd
  have hbc' : |z - x| ≤ 4 * (scoreDepth n x (⟨(a, c), hac⟩ : Window) .input : ℤ) := hbc
  linarith

end AffineTails
end TetrominoDeposition.Speed
