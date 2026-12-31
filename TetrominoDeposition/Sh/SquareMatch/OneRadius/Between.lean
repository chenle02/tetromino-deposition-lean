/- Le Chen. The unmodified portions and the two stretches of unchanged exterior. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Four

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

namespace Portions
variable {U : Set ℝ} (hp : Portions r U Finset.univ a₀ a₁)
include hp

lemma begin_mem (i) : a₀ i ∈ strips r i := (hp.first i (Finset.mem_univ _)).2
lemma end_mem (i) : a₁ i ∈ strips r i := (hp.last i (Finset.mem_univ _)).2

lemma end_le (i) : a₀ i ≤ a₁ i :=
  (hp.bounds i (Finset.mem_univ _) _ (hp.first i (Finset.mem_univ _))).2

lemma before_next (hr : 0 < r) {i j : Fin 4} (hij : i < j) :
    after (a₁ i) ≤ before (a₀ j) :=
  (earlier (a := after (a₁ i)) (b := before (a₀ j))
    (strips_lt hr i j hij _ (hp.end_mem i) _ (hp.begin_mem j))).le

lemma gap (hr : 0 < r) (hi : ∀ t ∈ U, ∃ i, t ∈ strips r i)
    {i j : Fin 4} (he : i.val + 1 = j.val) : Clear U (after (a₁ i)) (before (a₀ j)) := by
  intro t h₁ h₂ hu
  obtain ⟨k,hk⟩ := hi t hu
  have hm := hp.bounds k (Finset.mem_univ _) _ ⟨hu,hk⟩
  have hl := no_back h₁
  have hh := no_back h₂
  rcases lt_trichotomy k i with h|h|h
  · exact hl.not_ge (strips_lt hr _ _ h _ hk _ (hp.end_mem i)).le
  · subst k; exact hl.not_ge hm.2
  rcases (show j ≤ k by omega).eq_or_lt with h|h
  · subst k; exact hh.not_ge hm.1
  exact hh.not_ge (strips_lt hr _ _ h _ (hp.begin_mem j) _ hk).le

lemma earliest (hr : 0 < r) (hi : ∀ t ∈ U, ∃ i, t ∈ strips r i)
    {x : ℝ} (hx : x ∈ U) : a₀ 0 ≤ x := by
  obtain ⟨k,hk⟩ := hi x hx
  rcases (Fin.zero_le k).eq_or_lt with he|he
  · subst k; exact (hp.bounds _ (Finset.mem_univ _) _ ⟨hx,hk⟩).1
  exact (strips_lt hr _ _ he _ (hp.begin_mem 0) _ hk).le

lemma latest (hr : 0 < r) (hi : ∀ t ∈ U, ∃ i, t ∈ strips r i)
    {x : ℝ} (hx : x ∈ U) : x ≤ a₁ 3 := by
  obtain ⟨k,hk⟩ := hi x hx
  rcases (show k ≤ (3 : Fin 4) by omega).eq_or_lt with he|he
  · subst k; exact (hp.bounds _ (Finset.mem_univ _) _ ⟨hx,hk⟩).2
  exact (strips_lt hr _ _ he _ hk _ (hp.end_mem 3)).le

end Portions

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma used : ∀ u ∈ z.encounters Q, ∃ i, u ∈ strips r i := by
  rintro u ⟨_,e,he⟩
  exact P.strip _ he

lemma before_first (hz : Walk.Runs sk t.axis J z)
    (hp : Portions r (z.encounters Q) Finset.univ a₀ a₁) :
    Endpoints sk.axis none (first sk.base) (before (a₀ 0)) z.left.start
      (z.left.site (before (a₀ 0))) (z.left.restrict z.left.first (before (a₀ 0))) := by
  have hr := P.size.r_pos
  have h := Walk.times hr _ (hp.begin_mem 0)
  have ha := hz.left_on P.range.1 (before_layer _ (a₀ 0)) h.1 (h.2.1.mp (by decide)).le
  have hh : a₀ 0 < -r := by
    have h₀ : a₀ 0 < -(2*r)+1*r := (hp.begin_mem 0).2
    linarith
  have hc : Clear (z.encounters Q) z.left.first (before (a₀ 0)) :=
    fun _ _ hu ht => (no_back hu).not_ge (hp.earliest hr P.used ht)
  have hq := Walk.left_same P.off hc (h.2.1.mp (by decide)).le
  have he : Match.SeesSame t.axis sk.axis z.left z.left.first (before (a₀ 0)) := by
    intro x hl hu e
    refine (hq x hl hu e).trans (P.outside _ _ ?_)
    exact fun h => (no_back hu).not_ge (hh.le.trans (abs_le.mp h.1).1)
  obtain ⟨hc',e,f⟩ := Match.portion (cutting _) hz.left.1 (on_first hz.left.1) ha ha.2.1 he
  exact ⟨⟨hc'.1,hc'.2.1.trans hz.left.2.1,hc'.2.2⟩,e.trans (site_initial hz.left.1),f⟩

lemma after_last (hz : Walk.Runs sk t.axis J z)
    (hp : Portions r (z.encounters Q) Finset.univ a₀ a₁) :
    Endpoints sk.axis none (after (a₁ 3)) (last sk.base)
      (z.right.site (after (a₁ 3))) z.right.finish (z.right.restrict (after (a₁ 3)) z.right.last) := by
  have hr := P.size.r_pos
  have h := Walk.times hr _ (hp.end_mem 3)
  have hh : r < a₁ 3 := (hp.end_mem 3).1
  have ha := hz.right_on P.range.2.1 (after_layer _ (a₁ 3)) h.1 (hr.trans hh)
  have hc : Clear (z.encounters Q) (after (a₁ 3)) z.right.last :=
    fun _ hl _ ht => (no_back hl).not_ge (hp.latest hr P.used ht)
  have hq := Walk.right_same P.off hc (hr.trans hh).le
  have he : Match.SeesSame t.axis sk.axis z.right (after (a₁ 3)) z.right.last := by
    intro x hl hu e
    refine (hq x hl hu e).trans (P.outside _ _ ?_)
    exact fun h => (no_back hl).not_ge ((abs_le.mp h.1).2.trans hh.le)
  obtain ⟨hc',e,f⟩ := Match.portion (cutting _) hz.right.1 ha (on_last hz.right.1) ha.2.2 he
  exact ⟨⟨hc'.1,hc'.2.1,hc'.2.2.trans hz.right.2.2⟩,e,f⟩

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
