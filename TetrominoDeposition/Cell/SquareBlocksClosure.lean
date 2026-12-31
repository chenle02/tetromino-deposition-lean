/-
Le Chen. Independent blocks near the squares of the stationary blocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksTarget
public import TetrominoDeposition.Cell.SquareBlocksOne
public import TetrominoDeposition.Cell.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace SquareBlocksProof

/-- The width of the time turns the bound of the comparison into a power of m. -/
lemma width_power {l m : ℕ} {b : ℝ} (hm : 1 ≤ m) (hb : 0 < b)
    (hw : (l:ℝ) * (m:ℝ) ^ ((1:ℝ)/4) ≤ b ^ 2) :
    (Real.sqrt l / b) ^ ((2:ℝ)/7) ≤ (m:ℝ) ^ (-(1:ℝ)/28) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt l * (m:ℝ) ^ ((1:ℝ)/8) ≤ b := by
    refine (sq_le_sq₀ (by positivity) hb.le).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l), ← Real.rpow_natCast ((m:ℝ) ^ _),
      ← Real.rpow_mul m0.le]
    norm_num at hw ⊢
    exact hw
  have hq : Real.sqrt l / b ≤ (m:ℝ) ^ (-(1:ℝ)/8) := by
    rw [neg_div, Real.rpow_neg m0.le, div_le_iff₀ hb, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    exact hs
  calc _ ≤ ((m:ℝ) ^ (-(1:ℝ)/8)) ^ ((2:ℝ)/7) :=
        Real.rpow_le_rpow (by positivity) hq (by norm_num)
    _ = _ := by rw [← Real.rpow_mul m0.le]; norm_num

/-- Independence on the first factor of a product. -/
lemma indep_fst {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {R : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f g : Ω → ℝ}
    (mf : AEMeasurable f P) (mg : AEMeasurable g P) (h : IndepFun f g P) :
    IndepFun (fun p : Ω × Ω' => f p.1) (fun p => g p.1) (P.prod R) := by
  have hp : MeasurePreserving Prod.fst (P.prod R) P := measurePreserving_fst
  have key : ∀ {β : Type} [MeasurableSpace β] {k : Ω → β}, AEMeasurable k P →
      (P.prod R).map (fun p => k p.1) = P.map k := fun {β} _ {k} hk => by
    have hk' : AEMeasurable k ((P.prod R).map Prod.fst) := by rwa [hp.map_eq]
    have := AEMeasurable.map_map_of_aemeasurable hk' hp.measurable.aemeasurable
    rw [hp.map_eq] at this
    exact this.symm
  have mf' : AEMeasurable (fun p : Ω × Ω' => f p.1) (P.prod R) :=
    mf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have mg' : AEMeasurable (fun p : Ω × Ω' => g p.1) (P.prod R) :=
    mg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  refine (indepFun_iff_map_prod_eq_prod_map_map mf' mg').mpr ?_
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map mf mg).mp h
  rw [key mf, key mg, ← h1]
  exact key (k := fun ω => (f ω, g ω)) (mf.prodMk mg)

/-- Two errors with small second norms add to an error with a small second norm. -/
lemma second_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D E : Ω → ℝ} {a b : ℝ}
    (hD : MemLp D 2 P) (hE : MemLp E 2 P) (ha : (∫ ω, D ω ^ 2 ∂P) ≤ a)
    (hb : (∫ ω, E ω ^ 2 ∂P) ≤ b) :
    MemLp (fun ω => D ω + E ω) 2 P ∧ (∫ ω, (D ω + E ω) ^ 2 ∂P) ≤ 2 * (a + b) := by
  have h := hD.add hE
  refine ⟨h, ?_⟩
  have i := (hD.integrable_sq.add hE.integrable_sq).const_mul 2
  refine (integral_mono h.integrable_sq i fun ω => ?_).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (D ω - E ω)]
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (integral_add hD.integrable_sq hE.integrable_sq).trans_le (add_le_add ha hb)

/-- The sites read by one block. -/
def blockSites (y : ℤ) (l r : ℕ) : Finset ℤ := Finset.Icc (y - r) (y + l + r)

lemma sites_left {y i : ℤ} {l r : ℕ} (h : distance i y ≤ r) : i ∈ blockSites y l r := by
  have h1 := abs_le.mp h
  have a : -(r:ℤ) ≤ i - y := by exact_mod_cast h1.1
  have b : i - y ≤ (r:ℤ) := by exact_mod_cast h1.2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma sites_right {y i : ℤ} {l r : ℕ} (h : distance i (y+l) ≤ r) : i ∈ blockSites y l r := by
  have h1 := abs_le.mp h
  have a : -(r:ℤ) ≤ i - (y+l) := by exact_mod_cast h1.1
  have b : i - (y+l) ≤ (r:ℤ) := by exact_mod_cast h1.2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Blocks whose indices are far apart read disjoint sets of sites. -/
lemma sites_disjoint {l m r : ℕ} (hl : 1 ≤ l) (hr : (r:ℝ) ≤ l * Real.sqrt m / 8) (x : ℤ)
    {i j : ℕ} (h : 3 + Real.sqrt m / 4 < |(i:ℝ) - j|) :
    Disjoint (blockSites (x + (i:ℤ)*l) l r) (blockSites (x + (j:ℤ)*l) l r) := by
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have key : ∀ a b : ℕ, 3 + Real.sqrt m / 4 < (b:ℝ) - a →
      Disjoint (blockSites (x + (a:ℤ)*l) l r) (blockSites (x + (b:ℤ)*l) l r) := by
    intro a b hab
    have h1 : (x:ℝ) + a*l + l + r < x + b*l - r := by
      nlinarith [mul_lt_mul_of_pos_right hab (show (0:ℝ) < l by linarith)]
    have h2 : x + (a:ℤ)*l + l + r < x + (b:ℤ)*l - r := by exact_mod_cast h1
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have := (Finset.mem_Icc.mp hz).2
    have := (Finset.mem_Icc.mp hz').1
    omega
  rcases le_total (i:ℝ) j with hij | hij
  · refine key i j ?_
    rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at h
  · refine (key j i ?_).symm
    rwa [abs_of_nonneg (by linarith)] at h

end SquareBlocksProof

open SquareBlocksProof

/-- The squares of the stationary blocks are near squares of flat blocks that are
independent beyond a gap of order √m. -/
theorem squareBlocks : SquareBlocksSupply.{u} := by
  intro α ha v B σ hB hg hF hσ hflat hcmp K
  obtain ⟨C₁, t₁, hC₁, -, hcmp⟩ := hcmp
  obtain ⟨hprob, -, -, -, -, -, hlaw⟩ := hσ
  obtain ⟨C₂, m₀, hC₂, hm₀, hone⟩ := confined_block hB hg hF hflat t₁ K
  refine ⟨2 * (C₁ + C₂), m₀, by positivity, hm₀, ?_⟩
  intro m hm l hl hlm x
  obtain ⟨S, r, hS, hBS, hw, hr, hone⟩ := hone m hm l hl hlm
  obtain ⟨Ω, _, P, _, N, M, hc⟩ := bits_exist.{u} α
  have hm1 : 1 ≤ m := hm₀.trans hm
  have eS : (((S:ℕ):Time):ℝ) = S := by simp
  let Y₀ := fun (j : ℕ) (ω : Ω) =>
    (limited .path (x + (j:ℤ)*l + l) r (N ω) (M ω) (S:Time) 0 -
      limited .path (x + (j:ℤ)*l) r (N ω) (M ω) (S:Time) 0) / Real.sqrt l
  let F := fun (j : ℕ) (ω : Ω) =>
    (Endgame.height (N ω) (M ω) (S:Time) (x + (j:ℤ)*l + l) 0 -
      Endgame.height (N ω) (M ω) (S:Time) (x + (j:ℤ)*l) 0) / Real.sqrt l
  let Z := fun (j : ℕ) (p : Ω × Profile ℝ) => Gaussian.increment l x j
    (fun i => Endgame.height (N p.1) (M p.1) (S:Time) i p.2)
  have h1 := fun j : ℕ => hone Ω P N M hc (x + (j:ℤ)*l)
  have mY : ∀ j, AEMeasurable (Y₀ j) P := fun j => (h1 j).1
  have hfst : MeasurePreserving Prod.fst (P.prod σ) P := measurePreserving_fst
  refine ⟨Ω × Profile ℝ, inferInstance, P.prod σ, inferInstance, Z, fun j p => Y₀ j p.1,
    ?_, fun j => (mY j).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_, ?_, ?_⟩
  · have h := (hlaw Ω P N M hc (S:Time)).1
    have hf : Measurable (fun (X : Profile ℝ) (j : ℕ) => Gaussian.increment l x j X) := by
      unfold Gaussian.increment; fun_prop
    have g : HasLaw (fun (X : Profile ℝ) (j : ℕ) => Gaussian.increment l x j X)
        (σ.map fun X j => Gaussian.increment l x j X) σ := ⟨hf.aemeasurable, rfl⟩
    refine (g.comp h).congr (Eventually.of_forall fun p => ?_)
    funext j
    simp [Z, Gaussian.increment, Ages.repin]
  · intro j
    obtain ⟨-, h2, h3, -, -⟩ := h1 j
    obtain ⟨d1, d2⟩ := hcmp Ω P N M hc (S:Time) (by rw [eS]; exact hS) l hl x j
    rw [eS] at d2
    have d3 := d2.trans (mul_le_mul_of_nonneg_left (width_power hm1 hBS hw) hC₁.le)
    have e1 : MemLp (fun p : Ω × Profile ℝ => F j p.1 ^ 2 - Y₀ j p.1 ^ 2) 2 (P.prod σ) :=
      h2.comp_measurePreserving hfst
    have e2 : (∫ p : Ω × Profile ℝ, (F j p.1 ^ 2 - Y₀ j p.1 ^ 2) ^ 2 ∂P.prod σ) ≤
        C₂ * (m:ℝ) ^ (-(1:ℝ)/28) := by
      have := integral_fun_fst (μ := P) (ν := σ) fun ω => (F j ω ^ 2 - Y₀ j ω ^ 2) ^ 2
      rw [probReal_univ, one_smul] at this
      exact this.trans_le h3
    obtain ⟨a1, a2⟩ := second_add d1 e1 d3 e2
    have e : ∀ p : Ω × Profile ℝ, (Z j p ^ 2 - Gaussian.increment l x j
        (fun i => Endgame.height (N p.1) (M p.1) (S:Time) i 0) ^ 2) +
        (F j p.1 ^ 2 - Y₀ j p.1 ^ 2) = Z j p ^ 2 - Y₀ j p.1 ^ 2 := fun p => by
      have : Gaussian.increment l x j
        (fun i => Endgame.height (N p.1) (M p.1) (S:Time) i 0) = F j p.1 := rfl
      rw [this]; ring
    refine ⟨a1.congr_norm ?_ (Eventually.of_forall fun p => congrArg _ (e p)), ?_⟩
    · exact (a1.aestronglyMeasurable).congr (Eventually.of_forall e)
    · refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))).trans
        (a2.trans_eq (by ring))
      exact congrArg (· ^ 2) (e p).symm
  · intro j
    obtain ⟨-, -, -, h4, h5⟩ := h1 j
    refine ⟨h4.comp_fst σ, ?_⟩
    have := integral_fun_fst (μ := P) (ν := σ) fun ω => Y₀ j ω ^ 4
    rw [probReal_univ, one_smul] at this
    exact this.trans_le (h5.trans (by linarith))
  · intro i j hij
    refine indep_fst (mY i) (mY j) ?_
    have h := confined_indep hc (sites_disjoint hl hr x hij) (S:Time)
      (y := x + (i:ℤ)*l + l) (y' := x + (i:ℤ)*l) (z := x + (j:ℤ)*l + l) (z' := x + (j:ℤ)*l)
      (r := r) (fun _ => sites_right) (fun _ => sites_left)
      (fun _ => sites_right) (fun _ => sites_left)
    exact h.comp (measurable_id.div_const (Real.sqrt l)) (measurable_id.div_const (Real.sqrt l))

end TetrominoDeposition.Cell
