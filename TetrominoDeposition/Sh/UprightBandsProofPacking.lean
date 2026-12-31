/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Packing at
bounded total cost, then extraction of individually cheap crossings. Adapted from
Shells.Interior, FlowFractional, PackTotal, FlowProof, CheapHalf.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofQuantile
public import TetrominoDeposition.Shells.Interior.CheapHalf

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

lemma flow_fractional {X : AxisZ} (h : RegularAxis X) {J : Set ℤ} (hJ : J.Finite)
    (a b v d : ℝ) {k : ℕ} (hk : 0 < k) :
    Light a b v d J X k ∨
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → History) (m : ι → ℝ),
      (∀ j, BoxCrossing v a b d J X (p j)) ∧ (∀ j, 0 ≤ m j) ∧
      (∑ j, m j) = k ∧ ∀ c i, Vertex a b J X c i →
        (∑ j, if (p j).site c = i then m j else 0) ≤ 1 := by
  classical
  let V := vertices a b J X
  let : Fintype V := (vertices_finite h hJ a b).fintype
  let P := {p | BoxCrossing v a b d J X p}
  let x := fun (p : P) (i : V) => p.1.site i.1.1 = i.1.2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases flow_dual x k hk' with ⟨w,hw,ht,hs⟩ | ⟨ι,I,p,m,hm,ht,hcap⟩
  · left
    let e := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V,fun j => (e j).1.1,fun j => (e j).1.2,
      fun j => w (e j),fun j => ⟨(e j).2,hw (e j)⟩,?_,?_⟩
    · exact (Fintype.sum_equiv e _ w fun _ => rfl).trans_lt ht
    · intro p hp
      refine (hs ⟨p,hp⟩).trans_eq ?_
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · right
    exact ⟨ι,I,fun j => (p j).1,m,fun j => (p j).2,hm,ht,fun c i hci => hcap ⟨(c,i),hci⟩⟩

section
open Pack
variable {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History}
  {m : ι → ℝ} {a b d v : ℝ} {k : ℕ}

lemma packed (hr : Rounding X J m p v (before a) (after b))
    (ht : (∑ i, m i) = k)
    (hcap : ∀ c x, Vertex a b J X c x → (∑ i, if (p i).site c = x then m i else 0) ≤ 1)
    (hc : (∑ i, m i * ((p i).restrict (before a) (after b)).bandCost v) ≤ k*d) :
    Packed a b v d J X k := by
  obtain ⟨F,hf,he,hr⟩ := hr
  rw [ht] at he hr
  obtain ⟨t,ht',hs⟩ := offset hf k
  choose q hq hqJ hcost hsite using (fun i : Fin k => hr _ (offset_mem ht' i))
  refine ⟨q,fun i => ⟨hq i,hqJ i⟩,?_,?_⟩
  · intro i j hne
    apply apart_of_vertices (hq i) (hq j) (hqJ i) (hqJ j)
    intro c hh hv h
    have hj := hsite j c hh
    rw [← h] at hj
    exact hne ((hsite i c hh).same_index hj (hcap _ _ hv))
  · exact (Finset.sum_congr rfl (fun i _ => (hcost i).symm)).trans_le
      (hs.trans (he.trans_le hc))

end

/-- On a regular record satisfying the S0 cutting laws, either the box
admits a light cover or it contains disjoint crossings whose total cost
is at most the sum of the individual budgets. -/
theorem alternative : ∀ X, RegularAxis X → Cutting X →
    ∀ a b : ℝ, a < b → ∀ J : Set ℤ, J.Finite → ∀ v d : ℝ, ∀ k : ℕ, 0 < k →
      Light a b v d J X k ∨ Packed a b v d J X k := by
  intro X hx hc a b _ J hJ v d k hk
  rcases flow_fractional hx hJ a b v d hk with h | ⟨ι,I,p,m,hp,hm,ht,hcap⟩
  · exact .inl h
  right
  have hs : Pack.Strip X J p (before a) (after b) := by
    refine ⟨fun i => (hp i).1.1.1,fun i => (hp i).2,.inl rfl,.inr (.inl rfl),?_⟩
    intro i
    obtain ⟨hi,ha,hb⟩ := (hp i).1.1
    rw [← ha,← hb]
    exact ⟨le_rfl,hi.2.2.1,le_rfl⟩
  refine packed (round hs hx hc hm v) ht hcap ?_
  calc
    _ ≤ ∑ i, m i * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := (hp i).1.1
      rw [← hh.2.1, ← hh.2.2, Variables.full_cut hh.1]
      exact mul_le_mul_of_nonneg_left (hp i).1.2 (hm i)
    _ = _ := by rw [← Finset.sum_mul,ht]

variable {X : AxisZ} {a b v d r : ℝ} {J : Set ℤ} {k : ℕ}

lemma cheap_many (hd : 0 < d+r) (h : Packed a b v d J X (2*k))
    (hl : ∀ p : History, p.Across X none (before a) (after b) → p.start ∈ J → -r ≤ p.bandCost v)
    (hs : ∀ p : History, p.Across X none (before a) (after b) → p.start = p.site (before a)) :
    ManyCrossings v a b (2*d+r) J k X := by
  obtain ⟨p,hp,ha,hc⟩ := h
  have he (j) : (p j).start ∈ J := by
    rw [hs _ (hp j).1]
    exact (hp j).2 _ ⟨.inl rfl,(hp j).1.2.1.le,
      (hp j).1.2.1.symm.le.trans (hp j).1.1.2.2.1⟩
  obtain ⟨e,hle⟩ := cheap_half hd (fun j => (p j).bandCost v)
    (fun j => hl _ (hp j).1 (he j)) hc
  exact ⟨p ∘ e,fun j => ⟨⟨(hp _).1,hle j⟩,(hp _).2⟩,
    fun _ _ hij => ha (e.injective.ne hij)⟩

end TetrominoDeposition.Shells.Interior.BarBand
