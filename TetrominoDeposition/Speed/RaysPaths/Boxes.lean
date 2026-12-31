/-
Le Chen. Connecting every ordered pair in a short spatial interval. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Speed.AffineTails.BoxSpecialize

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell

def band (b : ℤ) (L : ℕ) : Finset ℤ := Finset.Icc (b - L) (b + L)

lemma mem_band {x b : ℤ} {L : ℕ} :
    x ∈ band b L ↔ |(x:ℝ) - b| ≤ L := by
  rw [band,Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h,k⟩
    have h' : (b:ℝ)-L ≤ x := by exact_mod_cast h
    have k' : (x:ℝ) ≤ b+L := by exact_mod_cast k
    constructor <;> linarith
  · rintro ⟨h,k⟩
    constructor
    · exact_mod_cast (show (b:ℝ) - L ≤ x by linarith)
    · exact_mod_cast (show (x:ℝ) ≤ b + L by linarith)

lemma card_band (b : ℤ) (L : ℕ) : (band b L).card = 2*L+1 := by
  rw [band, Int.card_Icc]
  omega

def width (C D : ℝ) := ⌈C*D⌉₊

def pad (d : ℝ) (L : ℕ) := ⌈(6*(L:ℝ)+8)/d⌉₊

lemma pad_bounds {d C D : ℝ} (hd : 0 < d) (hc : 0 < C) (hD : 1 ≤ D) :
    let L := width C D
    C*D ≤ L ∧ (L:ℝ) ≤ (C+1)*D ∧ 6*(L:ℝ)+8 ≤ d * pad d L ∧
    (pad d L : ℝ) ≤ ((6*(C+1)+8)/d+1)*D := by
  intro L
  have hD' : 0 < D := by linarith
  have hL : (L : ℝ) ≤ (C+1)*D := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hc.le hD'.le)
    unfold L width
    linarith
  refine ⟨Nat.le_ceil _,hL,?_,?_⟩
  · rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  · refine (Nat.ceil_lt_add_one (show 0 ≤ (6*(L:ℝ)+8)/d by positivity)).le.trans ?_
    rw [add_mul, div_mul_eq_mul_div,one_mul]
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) hd.le) hD

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Bits}

def missed (N : Ω → Counts) (B : Ω → Bits) (a : Time) (m : ℕ) (b : ℤ) (L : ℕ) :=
  ⋃ x ∈ band b L, ⋃ y ∈ band b L,
    {ω | passage (N ω) (marks (B ω)) a (a + m) x y < (0 : WithBot ℤ)}

lemma missed_le {d : ℝ} (a : Time) (m : ℕ) (b : ℤ) (L : ℕ) (hm : 6*(L:ℝ)+8 ≤ d*m)
    (h : ∀ x y : ℤ, P.real {ω | passage (N ω) (marks (B ω)) a (a + m) x y <
       (0 : WithBot ℤ)} ≤ Real.exp (|((x-y:ℤ):ℝ)| - d*m)) :
    P.real (missed N B a m b L) ≤ 1/8 := by
  let J := band b L
  let Z := Real.exp (2*L - d*m)
  let E := fun (x y : ℤ) =>
    {ω | passage (N ω) (marks (B ω)) a (a + m) x y < (0 : WithBot ℤ)}
  have card : (J.card : ℝ) ≤ Real.exp (2*L) := by
    unfold J
    rw [card_band]
    push_cast
    exact Real.add_one_le_exp _
  have h1 : ∀ x ∈ J, P.real (⋃ y ∈ J, E x y) ≤ J.card * Z := by
    intro x hx
    refine (measureReal_biUnion_finset_le J (E x)).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => (h x y).trans ?_
    apply Real.exp_le_exp.mpr
    rw [Int.cast_sub]
    have he := abs_sub_le (x:ℝ) b y
    rw [abs_sub_comm (b:ℝ)] at he
    linarith [(mem_band.mp hx),(mem_band.mp hy)]
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [nsmul_eq_mul] at h2
  refine ((measureReal_biUnion_finset_le J (fun x => ⋃ y ∈ J, E x y)).trans h2).trans ?_
  have hz : 0 ≤ Z := (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (2*L) * (Real.exp (2*L) * Z) := by gcongr
    _ ≤ Real.exp (-8) := by
      unfold Z
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    _ ≤ 1/8 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])

end TetrominoDeposition.Speed.RaysPaths
