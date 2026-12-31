/-
Le Chen. Unit A3 AffineCombination: joining block routes along consecutive
time windows and producing a decomposition of the joined route at a cut of one
block. Lists follow `join_route` order: the later-time list comes first.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.RouteLocal
public import TetrominoDeposition.Cell.JoinRoute

@[expose] public section
noncomputable section

open MeasureTheory Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def blkList (lists : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => lists k ++ blkList lists k

def blkWts (wts : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => blkWts wts k + wts k

lemma join_blocks_route {n : Counts} {B : Bits} {cuts : ℕ → Time}
    (hcuts : Monotone cuts) (pos wts : ℕ → ℤ) (lists : ℕ → List ℤ) (k : ℕ)
    (hblk : ∀ j, j < k → Route n (marks B) (cuts j) (pos (j + 1))
      (Ioc (cuts j) (cuts (j + 1))) (lists j) (pos j) (wts j)) :
    Route n (marks B) (cuts 0) (pos k) (Ioc (cuts 0) (cuts k))
      (blkList lists k) (pos 0) (blkWts wts k) := by
  induction k with
  | zero =>
    simp only [blkList, blkWts]
    exact Route.stop (by simp)
  | succ k ih =>
    have hroute_k := ih (fun j hj => hblk j (by omega))
    have hblk_k := hblk k (by omega)
    have h01 : cuts 0 ≤ cuts k := hcuts (Nat.zero_le k)
    have h12 : cuts k ≤ cuts (k + 1) := hcuts (by omega)
    have hj := join_route h01 h12 hblk_k hroute_k
    simpa only [blkList, blkWts, Nat.add_zero] using hj

lemma block_cut_decomp {n : Counts} {B : Bits} {cuts : ℕ → Time}
    (hcuts : Monotone cuts) (pos wts : ℕ → ℤ) (lists : ℕ → List ℤ)
    (j : ℕ) (k : ℕ) (hj : j < k)
    (hblk : ∀ i, i < k → Route n (marks B) (cuts i) (pos (i + 1))
      (Ioc (cuts i) (cuts (i + 1))) (lists i) (pos i) (wts i))
    {r : Time} {z_b : ℤ} {l_b e_b : List ℤ} (a_b d_b : ℤ)
    (hlb : Route n (marks B) r (pos (j + 1)) (Ioc r (cuts (j + 1))) l_b z_b d_b)
    (heb : Route n (marks B) (cuts j) z_b (Ioc (cuts j) r) e_b (pos j) a_b)
    (hcatb : lists j = l_b ++ e_b) (hwb : wts j = a_b + d_b)
    (hjr : cuts j ≤ r) (hrj : r ≤ cuts (j + 1)) :
    ∃ (L E : List ℤ) (wE wL : ℤ),
      Route n (marks B) r (pos k) (Ioc r (cuts k)) L z_b wL ∧
      Route n (marks B) (cuts 0) z_b (Ioc (cuts 0) r) E (pos 0) wE ∧
      blkList lists k = L ++ E ∧ blkWts wts k = wE + wL := by
  induction k generalizing l_b e_b with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j < k
    · have hblk_k : ∀ i, i < k → Route n (marks B) (cuts i) (pos (i + 1))
        (Ioc (cuts i) (cuts (i + 1))) (lists i) (pos i) (wts i) :=
        fun i hi => hblk i (by omega)
      obtain ⟨L, E, wE, wL, hL, hE, hLE, hAB⟩ :=
        ih (l_b := l_b) (e_b := e_b) (by omega) hblk_k hlb heb hcatb
      have hblk_last := hblk k (by omega)
      have hrk : r ≤ cuts k := by
        have h1 : cuts (j + 1) ≤ cuts k := hcuts (by omega)
        exact hrj.trans h1
      have hkk1 : cuts k ≤ cuts (k + 1) := hcuts (by omega)
      have hjoinL := join_route hrk hkk1 hblk_last hL
      have hL' : Route n (marks B) r (pos (k + 1)) (Ioc r (cuts (k + 1)))
          (lists k ++ L) z_b (wL + wts k) := hjoinL
      refine ⟨lists k ++ L, E, wE, wL + wts k, hL', hE, ?_, ?_⟩
      · simp only [blkList, hLE]
        rw [List.append_assoc]
      · have hbw : blkWts wts (k + 1) = blkWts wts k + wts k := rfl
        rw [hbw, hAB]
        omega
    · have hjeq : j = k := by omega
      subst j
      have hck : cuts 0 ≤ cuts k := hcuts (Nat.zero_le k)
      have hckr : cuts k ≤ r := hjr
      have hfullk : Route n (marks B) (cuts 0) (pos k) (Ioc (cuts 0) (cuts k))
          (blkList lists k) (pos 0) (blkWts wts k) :=
        join_blocks_route hcuts pos wts lists k (fun i hi => hblk i (by omega))
      have hjoinE := join_route hck hckr heb hfullk
      have hjoinE' : Route n (marks B) (cuts 0) z_b (Ioc (cuts 0) r)
          (e_b ++ blkList lists k) (pos 0) (blkWts wts k + a_b) := hjoinE
      refine ⟨l_b, e_b ++ blkList lists k, blkWts wts k + a_b, d_b, ?_, ?_, ?_, ?_⟩
      · exact hlb
      · exact hjoinE'
      · simp only [blkList, hcatb]
        rw [List.append_assoc]
      · have hbw : blkWts wts (k + 1) = blkWts wts k + wts k := rfl
        rw [hbw, hwb]
        omega

end A3
end Rays
end TetrominoDeposition.Speed
