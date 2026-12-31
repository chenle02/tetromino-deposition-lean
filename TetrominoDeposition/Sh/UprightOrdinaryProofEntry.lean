/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Maximizers, free offers
and prescribed pairs.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofControl
public import TetrominoDeposition.Shells.Variables.Extrema

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

variable {S : Scales} {v s K A w d : ℝ} {n : Counts}
  {a b : Layer} {i : ℤ} {j : Option ℤ} {p r : History}

lemma order_cost (hp : path n a b p) (hr : path n a b r) (h : pay r ≤ pay p + d) :
    cost v p ≤ cost v r + d := by
  rw [cost, cost, History.duration, History.duration, hp.2.1, hp.2.2, hr.2.1, hr.2.2]
  linarith

lemma tested_of_entry (hp : entry n a b i j p)
    (hj : ∀ x, j = some x → |(x : ℝ) - i| ≤ w)
    (h : ∀ r, entry n a b i j r → pay r ≤ pay p + d) :
    Tested (Anchor.axis n) a b v w d p := by
  refine ⟨hp.1, ?_⟩
  cases j with
  | none =>
    left
    intro r hr hi
    exact order_cost hp.1 hr (h r ⟨hr, hi.trans hp.2.1, by simp⟩)
  | some z =>
    right
    have hfin := hp.2.2 z rfl
    refine ⟨by rw [hp.2.1, hfin]; exact hj z rfl, ?_⟩
    intro r hr
    refine order_cost hp.1 hr.1 (h r ⟨hr.1,hr.2.1.trans hp.2.1,?_⟩)
    rintro _ h'
    cases h'
    exact hr.2.2.trans hfin

/-- Use the same offer in the comparison. A free offer is independent
of the final site, and a pair offer keeps both of its sites. -/
lemma tested_of_contender {k : ℕ} {pairs : Bool} {L : Tickets k}
    (hp : contender n a b (price pairs L) d p)
    (hj : pairs = true → |(p.finish : ℝ) - p.start| ≤ w) :
    Tested (Anchor.axis n) a b v w d p := by
  obtain ⟨hp, _, M, ⟨u, hu, rfl⟩, hM, hd⟩ := hp
  have compare (r : History) (hr : path n a b r)
      (hr' : price pairs L r.start r.finish u) : cost v p ≤ cost v r + d := by
    have hle : u + pay r ≤ M := hM.2 ⟨r,hr,u,hr',rfl⟩
    exact order_cost hp hr (by linarith)
  refine ⟨hp, ?_⟩
  cases pairs with
  | false =>
    left
    intro r hr hi
    apply compare r hr
    rw [hi]
    exact hu
  | true =>
    right
    refine ⟨hj rfl, ?_⟩
    intro r hr
    apply compare r hr.1
    rw [hr.2.1, hr.2.2]
    exact hu

lemma entry_bounds
    (hfin : {p | path n a b p ∧ p.start = i}.Finite)
    (hconn : ∀ x : ℤ, |(x : ℝ) - i| ≤ w →
      ∃ p, Endpoints (Anchor.axis n) none a b i x p)
    (hpart : ∀ p : History, p.start = i → Tested (Anchor.axis n) a b v w (K*S.B s) p →
      Portions S v s A p)
    (hw : 0 ≤ w) (hd : 0 ≤ K * S.B s) (ht : s ≤ time b - time a)
    (hj : ∀ x, j = some x → |(x : ℝ) - i| ≤ w) :
    EntryBounds S v s K A n a b i j := by
  have hn : {p | entry n a b i j p}.Nonempty := by
    cases j with
    | none =>
      obtain ⟨p, hp, hi, -⟩ := hconn i (by simpa using hw)
      exact ⟨p, hp, hi, by simp⟩
    | some z =>
      obtain ⟨p, hp, hi, hz⟩ := hconn z (hj z rfl)
      exact ⟨p, hp, hi, by simpa using hz⟩
  have hf : {p | entry n a b i j p}.Finite :=
    hfin.subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have all (p : History) (hp : entry n a b i j p)
      (h : ∀ r, entry n a b i j r → pay r ≤ pay p + K*S.B s) : Portions S v s A p :=
    hpart p hp.2.1 (tested_of_entry hp hj h)
  refine ⟨?_, all⟩
  obtain ⟨p, hp, hm⟩ := Set.exists_max_image _ pay hf hn
  refine ⟨p, hp, hm, ?_⟩
  have hp' : path n a b p := hp.1
  have h := all p hp (fun r hr => (hm r hr).trans (le_add_of_nonneg_right hd))
  have hcost := (h p.first p.last (on_first hp'.1) (on_last hp'.1) hp'.1.2.2.1
    (by rw [hp'.2.1, hp'.2.2]; exact ht)).1
  rwa [full_cut hp'.1, hp'.2.1, hp'.2.2] at hcost

end TetrominoDeposition.Sh.Upright.Ordinary
