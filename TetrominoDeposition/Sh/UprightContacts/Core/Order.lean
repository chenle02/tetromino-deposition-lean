/-
Le Chen. I5. Uncrossing weighted arrivals and separating opposite labels. Book, Chapter
20. Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Prefix
public import TetrominoDeposition.Sh.UprightContacts.Core.Switch
public import TetrominoDeposition.Sh.UprightPathsProofGeometry

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {s r t : Time} {x y i j a z : ℤ} {A B : Sources}

/-- In quarter units a move earns three and a stay earns four. -/
def quarterUnits (cs : List ℤ) : ℕ := 3 * cs.length + cs.count 0

lemma reward_full (cs : List ℤ) : reward (3/4) cs = (quarterUnits cs : ℝ) / 4 := by
  unfold reward quarterUnits
  push_cast
  ring

lemma reward_le_length (cs : List ℤ) : reward (3/4) cs ≤ cs.length :=
  (reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs).2

open Shells.CuttingPlanarity in
/-- Exchanging the two suffixes at a meeting preserves the sum of the two rewards. -/
lemma best_monge (hp : PathMaxima) (hn : good n) (hst : s ≤ t)
    (hij : i < j) (hxy : x < y) :
    best (3/4) n full s t j x + best (3/4) n full s t i y ≤
      best (3/4) n full s t i x + best (3/4) n full s t j y := by
  by_cases hx : best (3/4) n full s t j x = ⊥
  · rw [hx, WithBot.bot_add]
    exact bot_le
  by_cases hy : best (3/4) n full s t i y = ⊥
  · rw [hy, WithBot.add_bot]
    exact bot_le
  have H := ((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 s t hst
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨_, h₁⟩ := ((((H x).2.2.1 j).2.1 u).mp hu.symm).1
  obtain ⟨_, h₂⟩ := ((((H y).2.2.1 i).2.1 v).mp hv.symm).1
  obtain ⟨p, hp₁, hpx, hpj, _, hpu⟩ := (PathProof.moves_iff hn hst).mp h₁
  obtain ⟨q, hq₁, hqy, hqi, _, hqv⟩ := (PathProof.moves_iff hn hst).mp h₂
  obtain ⟨c, hm⟩ := crossing (Anchor.axis_regular hn.1) hp₁ hq₁
    (by rw [hpx, hqy]; exact hxy.le) (by rw [hqi, hpj]; exact hij.le)
  obtain ⟨hl, hr, he⟩ := PathProof.exchange hn (Anchor.span_pre hst) hp₁ hq₁ hm
  obtain ⟨_, hlx, hli, _⟩ := meet_join (cutting _) hp₁ hq₁ hm
  obtain ⟨_, hry, hrj, _⟩ := meet_join (cutting _) hq₁ hp₁ (meet_symm hm)
  have ml := (PathProof.moves_iff hn hst).mpr
    ⟨_, hl, hlx.trans hpx, hli.trans hqi, rfl, rfl⟩
  have mr := (PathProof.moves_iff hn hst).mpr
    ⟨_, hr, hry.trans hqy, hrj.trans hpj, rfl, rfl⟩
  rw [← hu, ← hv, ← WithBot.coe_add, ← hpu, ← hqv, ← he, WithBot.coe_add]
  exact add_le_add (move_le_best hp hn hst ml) (move_le_best hp hn hst mr)

/-- Label order on all reached sites for the upright bar. -/
lemma arrivalMonge (hp : PathMaxima) (hn : good n) (hst : s ≤ t) (hAB : Separated A B) :
    ArrivalMonge n t s A B :=
  arrivalMonge_of_best hAB fun _ _ _ _ hij hxy => best_monge hp hn hst hij hxy

lemma join_best (hc : CutLaw) (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (i z x : ℤ) :
    best (3/4) n full s r i z + best (3/4) n full r t z x ≤ best (3/4) n full s t i x :=
  (hc (3/4) (by constructor <;> norm_num) n hn full s r t hsr hrt i x).2.2 (mem_range_self z)

/-- The site of every split of a best prefix is an optimal cut site.
A ring at the splitting time belongs to the earlier piece. -/
lemma optimalCutSites_mem (hp : PathMaxima) (hc : CutLaw) (hn : good n)
    (hsr : s ≤ r) (hrt : r ≤ t) {p : ℤ × ℝ} (hx : p ∈ A)
    {l e : List ℤ} {d v : ℝ} (hl : moves (3/4) n full r p.1 (Ioc r t) l z d)
    (he : moves (3/4) n full s z (Ioc s r) e i v)
    (htop : arrivalScore n t s A i = ((v + d + p.2 : ℝ) : WithBot ℝ)) :
    z ∈ optimalCutSites n t r s A i := by
  refine le_antisymm ?_ (join_le_arrivalScore (join_best hc hn hsr hrt) A i z)
  rw [htop, add_assoc, WithBot.coe_add, WithBot.coe_add]
  exact add_le_add (move_le_best hp hn hsr he)
    ((add_le_add_left (move_le_best hp hn hrt hl) _).trans (offer_le_arrivalScore n t r z hx))

lemma opposite_disjoint (hc : CutLaw) (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t)
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hA : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hB : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
    Disjoint (optimalCutSites n t r s A i) (optimalCutSites n t r s B j) :=
  optimalCutSites_disjoint (join_best hc hn hsr hrt) hi hA hB

end TetrominoDeposition.Sh.Upright.IntegerContacts
