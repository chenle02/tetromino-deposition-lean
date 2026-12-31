/-
Le Chen. The number of centres, the parameter of the estimates, and one event for all old
estimates of the strip. The number of centres depends on r, its bound on K only. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Lines.Boxed
public import TetrominoDeposition.Shells.Lines.Inputs
public import TetrominoDeposition.Shells.Lines.Logs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Variables (Scales Shape)
open Interior (CostComparison)

variable {S : Scales} {v : ℝ → ℝ} {r s d t D C η : ℝ} {K : ℕ}

/-- The centres go from -m to m, in units W_s. -/
def centres (S : Scales) (r s D : ℝ) : ℕ := ⌈D*S.W r/S.W s⌉₊+1

theorem slot_centres (hW : 0 < S.W s) (hWr : 0 ≤ S.W r) {l : Datum} {n : ℕ}
    (hl : |l.at d (n*t)| ≤ D) : |(slot S r s d t l n:ℝ)| ≤ centres S r s D := by
  have h₁ : |S.W r*l.at d (n*t)/S.W s| ≤ D*S.W r/S.W s := by
    rw [abs_div,abs_mul,abs_of_pos hW,abs_of_nonneg hWr,mul_comm D]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hWr) hW.le
  have h₂ := abs_sub_round (S.W r*l.at d (n*t)/S.W s)
  have h₃ := abs_sub_abs_le_abs_sub (round (S.W r*l.at d (n*t)/S.W s):ℝ) (S.W r*l.at d (n*t)/S.W s)
  rw [abs_sub_comm] at h₃
  have h₄ := Nat.le_ceil (D*S.W r/S.W s)
  change |(round (S.W r*l.at d (n*t)/S.W s):ℝ)| ≤ ((⌈D*S.W r/S.W s⌉₊+1:ℕ):ℝ)
  push_cast
  linarith

theorem centres_le (hW : 0 < S.W s) (hWr : 0 ≤ S.W r) (hD : 0 ≤ D) (ht : 0 < t)
    (hWt : S.W r*t ≤ S.W s) : (centres S r s D:ℝ) ≤ D/t+2 := by
  have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ D*S.W r/S.W s by positivity)).le
  have h₂ : D*S.W r/S.W s ≤ D/t := by
    rw [div_le_div_iff₀ hW ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left hWt hD
  unfold centres
  push_cast
  linarith

theorem place_le (hW : 0 < S.W s) (hWr : 0 ≤ S.W r) (hD : 0 ≤ D)
    (i : Boxes K (centres S r s D)) : |place S s i| ≤ D*S.W r+2*S.W s := by
  have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ D*S.W r/S.W s by positivity)).le
  have h₂ : ((i.2.1:ℕ):ℝ) ≤ 2*(centres S r s D:ℕ) := by
    exact_mod_cast Nat.le_of_lt_succ i.2.1.isLt
  have h₃ : |((i.2.1:ℕ):ℝ)-centres S r s D| ≤ centres S r s D := by
    rw [abs_le]
    constructor <;> linarith [(i.2.1:ℕ).cast_nonneg (α := ℝ)]
  have h₄ : (centres S r s D:ℝ) ≤ D*S.W r/S.W s+2 := by
    unfold centres; push_cast; linarith
  rw [place,abs_mul,abs_of_pos hW]
  calc S.W s*|((i.2.1:ℕ):ℝ)-centres S r s D| ≤ S.W s*(D*S.W r/S.W s+2) :=
        mul_le_mul_of_nonneg_left (h₃.trans h₄) hW.le
    _ = _ := by field_simp

/-- The parameter u for K panels. -/
def load (b : ℝ) (K : ℕ) : ℝ := 1+Real.log (2+b*(K:ℝ)^3)

theorem load_log {b : ℝ} (hb : 0 ≤ b) : LogBound (load b) :=
  (LogBound.const 1).add (LogBound.log_pow hb 3)

theorem load_one {b : ℝ} (hb : 0 ≤ b) (K : ℕ) : 1 ≤ load b K := by
  have : 0 ≤ Real.log (2+b*(K:ℝ)^3) := Real.log_nonneg (by nlinarith [show 0 ≤ b*(K:ℝ)^3 by positivity])
  unfold load
  linarith

theorem load_ge {b x : ℝ} (hx : 0 < x) (h : x ≤ b*(K:ℝ)^3) : Real.log x ≤ load b K := by
  have := Real.log_le_log hx (show x ≤ 2+b*(K:ℝ)^3 by linarith)
  unfold load
  linarith

/-- The numbers of slabs and of boxes against the parameter. -/
theorem loads (hC : 0 < C) (hη : 0 < η) (hD : 0 ≤ D) (hd : 0 < d) (hK : 0 < K) {m : ℕ}
    (hm : (m:ℝ) ≤ D/(d/K)+2) :
    Real.log (((Fintype.card (Fin K × Fin K × Fin (2*m+1)):ℕ):ℝ)*C/(η/8)) ≤
        load (32*(2*D/d+5)*C/η) K ∧
      Real.log (((Fintype.card (Boxes K m):ℕ):ℝ)*C/(η/16)) ≤ load (32*(2*D/d+5)*C/η) K := by
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ : (0:ℝ) < K := by linarith
  have h₁ : (2*(m:ℝ)+1) ≤ (2*D/d+5)*K := by
    have : D/(d/K) = D/d*K := by field_simp
    rw [this] at hm
    have : (2*D/d+5)*K = 2*(D/d*K)+5*K := by ring
    linarith
  have hb : 0 ≤ 2*D/d+5 := by positivity
  have h₂ : (K:ℝ)*(K*(2*(m:ℝ)+1)) ≤ (2*D/d+5)*K^3 := by
    calc (K:ℝ)*(K*(2*(m:ℝ)+1)) ≤ K*(K*((2*D/d+5)*K)) := by gcongr
      _ = _ := by ring
  have h₃ : (K:ℝ)*((2*(m:ℝ)+1)*2) ≤ 2*((2*D/d+5)*K^3) := by
    have : (K:ℝ)*((2*(m:ℝ)+1)*2) ≤ 2*(K*(K*(2*(m:ℝ)+1))) := by
      have : (K:ℝ)*(2*(m:ℝ)+1) ≤ K*(K*(2*(m:ℝ)+1)) :=
        le_mul_of_one_le_left (by positivity) hK₁
      linarith
    linarith
  have hq : 0 < C/η := div_pos hC hη
  constructor
  · refine load_ge ?_ ?_
    · simp only [Fintype.card_prod,Fintype.card_fin]; push_cast; positivity
    · simp only [Fintype.card_prod,Fintype.card_fin]; push_cast
      calc (K:ℝ)*(K*(2*(m:ℝ)+1))*C/(η/8) = 8*(K*(K*(2*(m:ℝ)+1)))*(C/η) := by field_simp
        _ ≤ 32*((2*D/d+5)*K^3)*(C/η) := by
            refine mul_le_mul_of_nonneg_right ?_ hq.le
            have : 0 ≤ (2*D/d+5)*(K:ℝ)^3 := by positivity
            linarith
        _ = _ := by ring
  · refine load_ge ?_ ?_
    · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; push_cast; positivity
    · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; push_cast
      calc (K:ℝ)*((2*(m:ℝ)+1)*2)*C/(η/16) = 16*(K*((2*(m:ℝ)+1)*2))*(C/η) := by field_simp
        _ ≤ 32*((2*D/d+5)*K^3)*(C/η) :=
            mul_le_mul_of_nonneg_right (by linarith) hq.le
        _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}

/-- All old estimates of the strip, for the slabs of whole panels and all centres. -/
theorem old_event {F : Shape} {ε : ℝ} {κ : ℕ}
    (h : ∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
      ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
        P.real {ω | f ω ∉ A} ≤ C*Real.exp (-u) ∧
        ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ A →
          CostComparison S (v 0) F ε C κ a T y u X)
    (hs : 1 ≤ s) (K m : ℕ) (a : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    ∃ O : Set AxisZ, MeasurableSet O ∧ (Region.mk a (a+K*s) univ).Local (fun X => X ∈ O) ∧
      P.real {ω | f ω ∉ O} ≤
        Fintype.card (Fin K × Fin K × Fin (2*m+1))*(C*Real.exp (-u)) ∧
      ∀ X, RegularAxis X → (∀ n ≤ K, ∀ z, ¬ Launch X (a+n*s) z) → X ∈ O →
        ∀ m' j : ℕ, m'+j < K → ∀ c : Fin (2*m+1),
          CostComparison S (v 0) F ε C κ (a+m'*s) (((j:ℝ)+1)*s) (S.W s*(((c:ℕ):ℝ)-m)) u X := by
  have hs₀ : 0 < s := by linarith
  let j' : Fin K × Fin K × Fin (2*m+1) → ℕ := fun i => if (i.1:ℕ)+i.2.1 < K then i.2.1 else 0
  have hj' i : (i.1:ℕ)+j' i < K := by
    by_cases hi : (i.1:ℕ)+i.2.1 < K
    · simp [j',hi]
    · simp [j',hi]
  have hface i : a+((i.1:ℕ):ℝ)*s+((j' i:ℝ)+1)*s = a+(((i.1:ℕ)+j' i+1:ℕ):ℝ)*s := by
    push_cast; ring
  obtain ⟨O,hO,hl,hp,hc⟩ := slab_inputs h (fun i : Fin K × Fin K × Fin (2*m+1) => a+((i.1:ℕ):ℝ)*s)
    (fun i => ((j' i:ℝ)+1)*s) (fun i => S.W s*(((i.2.2:ℕ):ℝ)-m)) (lo := a) (hi := a+K*s)
    (fun i => hs.trans (le_mul_of_one_le_left hs₀.le (by linarith [(j' i).cast_nonneg (α := ℝ)])))
    hu (fun i => by have : 0 ≤ ((i.1:ℕ):ℝ)*s := by positivity
                    linarith)
    (fun i => by
      rw [hface]
      have : (((i.1:ℕ)+j' i+1:ℕ):ℝ) ≤ K := by exact_mod_cast hj' i
      have := mul_le_mul_of_nonneg_right this hs₀.le
      linarith)
  refine ⟨O,hO,hl,hp,fun X hx hq hX m' j hm c => ?_⟩
  have := hc X hx (fun i z => ⟨hq _ i.1.isLt.le z,by rw [hface]; exact hq _ (hj' i) z⟩) hX
    (⟨m',by omega⟩,⟨j,by omega⟩,c)
  simpa [j',hm] using this

end TetrominoDeposition.Shells.Lines
