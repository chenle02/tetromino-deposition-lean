/-
Le Chen. No sequence of diagrams with common constants has such record
times. The proofs are those of the library at one diagram; the diagram, its limit and its
clocks now depend on the index of the sequence. Book, Chapter 14, L:power-record-slope. First
text generated from GapTooFew, GapNoRow.
-/
module

public import TetrominoDeposition.Mix.GapFamilyPenalty
public import TetrominoDeposition.Mix.GapFamilyWinner
public import TetrominoDeposition.Ages.GapNoRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.GapFamily

open Ages Ages.Diagram Graphical Cell
open Ages.Diagram.GapRow (too_few_sum)

universe v

variable {cap t s b D δ ε η A β u M : ℝ} {n k : ℕ} {i : ℤ} {pos : Bool} (Y : GapFamily.{v} cap)

lemma too_few {β c : ℝ} (hb : 0 < β)
    (hc : 0 < c) (hp : Y.Penalty β)
    (hm : ∀ᶠ n in atTop, (Y.X n).mean (Y.time n) 0 ≤ Y.time n*(Y.X n).speed 0 - c*Y.B n) : False := by
  obtain ⟨δ,hd,N,T,hcount⟩ := GapNumbers.low_variation.{v} Y.num hc
  obtain ⟨C,hC,hwinner⟩ := GapNumbers.long_winner.{v} Y.num
  let ε := min (c/4) (β*δ/2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk,hN,hK⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop N).and (fraction_increase Y.num.hζ (C/ε)))).exists
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hA := one_le_mul_of_one_le_of_one_le hC (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  have hbad := hp _ hA ε he ((1/8)/(k:ℝ)) (by positivity)
  obtain ⟨n,hp',hm',hc'⟩ := (hbad.and (hm.and (Y.grow.eventually (eventually_ge_atTop T)))).exists
  let t := Y.time n
  let a (j : ℕ) := ((k-1-j:ℕ):ℝ)*t
  let W := C*k*Y.W n
  let E (j : ℕ) := {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧
    ∃ q, (Y.X n).HasScore (a j) t 0 x y ω q ∧
      t*(Y.X n).speed 0 + ε*Y.B n - β*Y.H n*|(x:ℝ)-y| < q}
  have ht : 0 ≤ t := zero_le_one.trans (Y.one n)
  have hE : (Y.X n).law.real (⋃ j ∈ Finset.range k, E j) ≤ 1/8 := by
    refine (measureReal_biUnion_finset_le _ E).trans ((Finset.sum_le_sum
      (fun j _ => hp' (a j) (mul_nonneg (Nat.cast_nonneg _) ht))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hk₀.ne']
  let A := {ω | (k:ℝ)*t*(Y.X n).speed 0-C*(k:ℝ)^(1-Y.num.ζ)*Y.B n ≤ (Y.X n).score 0 (k*t) 0 0 ω} ∩
    ((Y.X n).leaves (k*t) W)ᶜ
  have ha : (Y.X n).law.real Aᶜ ≤ 1/2 := hwinner (Y.holds n) (Y.one n) k hk
  have hu := (measureReal_union_le _ _).trans (add_le_add ha hE)
  have hall : (Y.X n).law.real univ ≤ 1/2+1/8+1/4 := by
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu (hcount (Y.holds n) k hN _ hc' hm')))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(Y.G n).kernel.1] with ω hω _
    by_cases hw : ω ∈ A
    · by_cases h : ω ∈ ⋃ j ∈ Finset.range k, E j
      · exact .inl (.inr h)
      have hW : 0 ≤ W := mul_nonneg (zero_le_one.trans hA) ((Y.G n).W_pos (Y.one n)).le
      obtain ⟨x,q,hx,hx',hs,hr⟩ := gap_pieces hω.1 hω.2 ht k hW hw.2
      have hq (j : ℕ) (hj : j < k) :
          q j ≤ t*(Y.X n).speed 0 + ε*Y.B n - β*Y.H n*|(x (j+1):ℝ)-x j| := by
        refine le_of_not_gt fun h' => h (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩)
        exact ⟨_,_,hx' _ hj,hx' _ hj.le,_,(hr j hj).1,h'⟩
      obtain ⟨hv,hs'⟩ := too_few_sum he (min_le_left _ _) (min_le_right _ _) hb
        ((Y.G n).H_pos (Y.one n)) ((Y.G n).B_pos (Y.one n)) (Y.WH n) hk hK
        ((show (k:ℝ)*t*(Y.X n).speed 0-C*(k:ℝ)^(1-Y.num.ζ)*Y.B n ≤ _ from hw.1).trans_eq hs.symm) hq
      exact .inr ⟨x,q,hx,hv,hs',fun j hj => (hr j hj).1⟩
    · exact .inl (.inl hw)
  norm_num [probReal_univ] at hall

include Y in
lemma impossible : False := by
  obtain ⟨β,hb,hs⟩ := Y.nonzero (fun _ he _ hd => Y.gain_lower he hd) Y.flat_negative
  have hp := Y.penalty hb hs
  exact Y.too_few hb (by norm_num : (0:ℝ) < 1/16) hp (Y.flat_deficit hb hp)

end TetrominoDeposition.Mix.GapFamily
