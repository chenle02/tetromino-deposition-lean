/-
Le Chen. A path cut at its used portions costs at least these portions less a constant
for each gap. Book, Chapter 16, E:tt-use.
-/
module

public import TetrominoDeposition.Exchange.MatchCompare
public import TetrominoDeposition.Exchange.MatchArrays

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X : AxisZ} {o : ZeroOption} {p : History} {v C e : ℝ}

/-- The portions of p in order after the layer a. Each is an interval of layers of p,
and each gap before a portion costs at least -C. -/
def Portions (o : ZeroOption) (p : History) (v C : ℝ) : Layer → List (Layer × Layer) → Prop
  | _, [] => True
  | a, z :: l => a ≤ z.1 ∧ z.1 ≤ z.2 ∧ p.On o z.1 ∧ p.On o z.2 ∧
      -C ≤ (p.restrict a z.1).cost v ∧ Portions o p v C z.2 l

/-- The last layer of the portions, or a if there are none. -/
def lastEnd : Layer → List (Layer × Layer) → Layer
  | a, [] => a
  | _, z :: l => lastEnd z.2 l

/-- From a on the path costs at least the portions, less C for each gap, and the bound e
of the part after the last portion. -/
theorem portions_low (hc : Cutting X) (hp : p.Valid X o) :
    ∀ (l : List (Layer × Layer)) (a : Layer), p.On o a → Portions o p v C a l →
      e ≤ (p.restrict (lastEnd a l) p.last).cost v →
      (l.map fun z => (p.restrict z.1 z.2).cost v).sum - l.length*C + e ≤
        (p.restrict a p.last).cost v
  | [], a, _, _, he => by simpa [lastEnd] using he
  | z :: l, a, ha, ⟨h1,h2,o1,o2,hg,hl⟩, he => by
      have ih := portions_low hc hp l z.2 o2 hl he
      have e1 := cut_cost hc hp ha o1 (on_last hp) h1 o1.2.2 v
      have e2 := cut_cost hc hp o1 o2 (on_last hp) h2 o2.2.2 v
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

/-- E:tt-use. The used strips F are listed in order by l, with their portions z after the
first mark a. The prefix to a and the part after the last portion have the normalized
costs of the class: m and κ are its least cost and the common suffix cost, which are not
bounded. If the path costs at most m less the four savings and 1, then every strip is
used and each portion saves nearly all it can. -/
theorem strips_used (hc : Cutting X) (hp : p.Valid X o) {F : Finset (Fin 4)} {l : List (Fin 4)}
    (hl : l.Nodup) (hF : l.toFinset = F) (z : Fin 4 → Layer × Layer) {a : Layer}
    {B g m κ c d H : ℝ} {s : Fin 4 → ℝ} (hB : 0 < B) (hcc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : p.On o a) (h1 : m - κ - c*B ≤ (p.restrict p.first a).cost v - g)
    (hz : Portions o p v (c*B) a (l.map z))
    (he : κ - c*B ≤ (p.restrict (lastEnd a (l.map z)) p.last).cost v)
    (hs : ∀ i, 10*H ≤ s i)
    (hb : ∀ i ∈ F, (-d - s i)*B ≤ (p.restrict (z i).1 (z i).2).cost v)
    (hV : p.cost v - g ≤ m - (∑ i, s i - 1)*B) (hH : 1+6*c+4*d < H) :
    F = Finset.univ ∧ ∀ i, (p.restrict (z i).1 (z i).2).cost v ≤ (H - s i)*B := by
  classical
  have h0 := portions_low hc hp _ _ ha hz he
  have h1' := cost_split hc hp ha v
  have hlen : l.length ≤ 4 := by simpa using hl.length_le_card
  have h2 : ((l.map z).map fun y => (p.restrict y.1 y.2).cost v).sum =
      ∑ i ∈ F, (p.restrict (z i).1 (z i).2).cost v := by
    rw [List.map_map,← hF,List.sum_toFinset _ hl]
    rfl
  rw [h2,List.length_map] at h0
  have h3 : (l.length:ℝ)*(c*B) ≤ 4*(c*B) := by
    have : (l.length:ℝ) ≤ 4 := by exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right this (by positivity)
  let b : Fin 4 → ℝ := fun i => (p.restrict (z i).1 (z i).2).cost v / B
  have hbB (i) : b i * B = (p.restrict (z i).1 (z i).2).cost v := div_mul_cancel₀ _ hB.ne'
  have h4 : ∑ i ∈ F, b i ≤ 1 - ∑ i, s i + 6*c := by
    refine le_of_mul_le_mul_right ?_ hB
    rw [Finset.sum_mul,Finset.sum_congr rfl fun i _ => hbB i]
    linarith
  have h5 : ∑ i, (if i ∈ F then b i + s i else s i) = ∑ i ∈ F, b i + ∑ i, s i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F) s]
    rw [Finset.sum_ite,Finset.sum_add_distrib]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    ring
  have h8 : ∀ i ∈ F, -d ≤ b i + s i := fun i hi => by
    have h := hb i hi
    rw [← hbB] at h
    linarith [le_of_mul_le_mul_right h hB]
  obtain ⟨h6,h7⟩ := all_used (F := F) (s := s) (b := b) (K := 1+6*c) hd (by positivity) hH hs
    h8 (by rw [h5]; linarith)
  refine ⟨h6,fun i => ?_⟩
  rw [← hbB]
  exact mul_le_mul_of_nonneg_right (by linarith [h7 i]) hB.le

end TetrominoDeposition.Exchange.Match
