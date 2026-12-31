/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Pair an outward leg with the
reflected return leg on fresh clocks. Adapted from Cell.PowerReturnPairs.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnChance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical hiding tick tick_succ tick_mono tick_zero
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.SpatialTest
open Cell.Return (blockBox order order_lt order_inj topSite tick tick_zero tick_succ
  tick_mono isLocal_iInter)

def pairTest (s₀ : Time) (m : ℕ) (i : ℤ) (k : ℕ) (σ : ℕ → ℕ) (ξ : ℕ → ℤ) {n : ℕ}
    (c : Fin n × Bool) : Set ClockField :=
  if c.2 then blockTest (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time)) i (i + ξ c.1)
    (σ c.1) k
  else mirrorTest (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time)) (i + ξ c.1) i (σ c.1) k

variable {s₀ : Time} {m n k : ℕ} {i : ℤ} {σ : ℕ → ℕ} {ξ : ℕ → ℤ}

lemma pairTest_local (c : Fin n × Bool) :
    IsLocal (blockBox (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time)) (topSite i ξ c) k)
      (pairTest s₀ m i k σ ξ c) := by
  obtain ⟨j,e⟩ := c
  cases e
  · exact mirrorTest_local _ _ _ _ _ _
  · exact blockTest_local _ _ _ _ _ _

/-- The test of the slab. -/
def slabTest (s₀ : Time) (m : ℕ) (i : ℤ) (k : ℕ) (σ : ℕ → ℕ) (ξ : ℕ → ℤ) (n : ℕ) :
    Set ClockField := ⋂ c : Fin n × Bool, pairTest s₀ m i k σ ξ c

theorem slabTest_local (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ)) {w : ℕ} (hw : 8*k+8 ≤ w) :
    IsLocal (box (s₀ + ((n*(2*m):ℕ):Time)) ((n*(2*m):ℕ):Time) i w)
      (slabTest s₀ m i k σ ξ n) := by
  refine isLocal_iInter fun c => (pairTest_local c).mono fun p v hv => ?_
  obtain ⟨h₁,h₂,h₃⟩ := hv
  have top : tick s₀ m (order c) + (m:Time) ≤ s₀ + ((n*(2*m):ℕ):Time) := by
    rw [← tick_succ]
    refine (tick_mono s₀ m (order_lt c)).trans (le_of_eq ?_)
    rw [tick]; congr 2; ring
  refine ⟨?_,?_,h₃.trans top⟩
  · have hz : |p.1 - i| ≤ (w:ℤ) := by
      have a := Finset.mem_Icc.1 h₁
      have b := abs_le.1 (hξ c.1 c.1.2)
      have hw' : 8*(k:ℤ)+8 ≤ w := by exact_mod_cast hw
      unfold topSite at a
      rw [abs_le]
      push_cast at a
      split_ifs at a <;> constructor <;> linarith [a.1, a.2, b.1, b.2]
    exact_mod_cast hz
  · rw [add_tsub_cancel_right]
    exact lt_of_le_of_lt (le_self_add : s₀ ≤ tick s₀ m (order c)) h₂

variable {n₀ : Counts} {w : ℕ}

/-- Geometric control at all intermediate layers by the number of
paid steps, relative to the start of each leg. -/
lemma leg_confined {s t : Time} {p : History} (hn : good n₀) (hst : s ≤ t)
    (hp : path n₀ (pre t) (pre s) p) (hk : (p.steps.length : ℝ) ≤ k)
    (hi : |(p.start:ℝ) - i| ≤ 4 * k) (hw : 8*k+8 ≤ w) :
    p.Confined none (band i w) := by
  intro c _
  have e : 8*(k:ℝ)+8 ≤ w := by exact_mod_cast hw
  change |(p.site c:ℝ) - i| ≤ w
  linarith only [abs_sub_le (p.site c:ℝ) p.start i,BarTest.Link.motion hn.1 (span_pre hst) hp c,
    hk,hi,e,Nat.cast_nonneg (α := ℝ) k]

lemma pair_path (hn : good n₀) (hr : good (reflectCounts n₀))
    (h : fieldOf n₀ full ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ))
    (hw : 8*k+8 ≤ w) (j : Fin n) :
    ∃ p, path n₀ (pre (tick s₀ m (2*(j+1)))) (pre (tick s₀ m (2*j))) p ∧
      p.start = i ∧ p.finish = i ∧ p.Confined none (band i w) ∧ 2*((σ j:ℝ)/4) ≤ pay p := by
  have hi := mem_iInter.1 h
  have up : fieldOf n₀ full ∈ blockTest (tick s₀ m (2*j+1)) (tick s₀ m (2*j+1) + (m:Time)) i
    (i + ξ j) (σ j) k := hi (j,true)
  have lo : fieldOf n₀ full ∈ mirrorTest (tick s₀ m (2*j)) (tick s₀ m (2*j) + (m:Time)) (i + ξ j) i
    (σ j) k := hi (j,false)
  obtain ⟨p,hp,h₁,h₂,hp',hkp⟩ := block_path hn le_self_add up
  obtain ⟨q,hq,h₃,h₄,hq',hkq⟩ := mirror_path hn hr le_self_add lo
  have cp := leg_confined (i := i) hn le_self_add hp hkp (by
    rw [h₁,sub_self,abs_zero]; positivity) hw
  have cq := leg_confined (i := i) hn le_self_add hq hkq (by
    rw [h₃,Int.cast_add,add_sub_cancel_left]
    exact_mod_cast hξ j j.2) hw
  rw [← tick_succ] at hp hq
  obtain ⟨hj,hf,hu⟩ := BarTest.Link.concatenate hp hq (h₂.trans h₃.symm)
  rw [show 2*((j:ℕ)+1) = 2*j+1+1 by omega]
  exact ⟨_,hj,h₁,hf.trans h₄,AnchorTest.confined_join hp hq (h₂.trans h₃.symm) cp cq,by linarith⟩

lemma slab_path (hn : good n₀) (hr : good (reflectCounts n₀))
    (h : fieldOf n₀ full ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ))
    (hw : 8*k+8 ≤ w) :
    ∀ r ≤ n, ∃ p, path n₀ (pre (tick s₀ m (2*r))) (pre s₀) p ∧
      p.start = i ∧ p.finish = i ∧ p.Confined none (band i w) ∧
      (∑ j ∈ Finset.range r, 2*((σ j:ℝ)/4)) ≤ pay p := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Nat.mul_zero,tick_zero,Finset.range_zero,Finset.sum_empty]
    obtain ⟨p,hp,hi,hs⟩ := AnchorTest.Connection.stay_on hn (span_pre (le_refl s₀)) i
    refine ⟨p,hp,hi,hs _,?_,BarTest.Link.pay_nn hn (span_pre (le_refl s₀)) hp⟩
    intro c _
    change |(p.site c:ℝ) - i| ≤ w
    rw [hs,sub_self,abs_zero]
    positivity
  | succ r ih =>
    intro hr'
    obtain ⟨q,hq,h₁,h₂,cq,eq⟩ := ih (by omega)
    obtain ⟨p,hp,h₃,h₄,cp,ep⟩ := pair_path hn hr h hξ hw ⟨r,by omega⟩
    obtain ⟨hj,hf,hu⟩ := BarTest.Link.concatenate hp hq (h₄.trans h₁.symm)
    refine ⟨_,hj,h₃,hf.trans h₂,AnchorTest.confined_join hp hq (h₄.trans h₁.symm) cp cq,?_⟩
    rw [Finset.sum_range_succ,hu,add_comm (pay p)]
    exact add_le_add eq ep

theorem slab_returns (hn : good n₀) (hr : good (reflectCounts n₀))
    (h : fieldOf n₀ full ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ))
    (hw : 8*k+8 ≤ w) :
    returns n₀ s₀ ((n*(2*m):ℕ):Time) i w (∑ j ∈ Finset.range n, 2*((σ j:ℝ)/4)) := by
  obtain ⟨p,hp,g⟩ := slab_path hn hr h hξ hw n le_rfl
  have e : tick s₀ m (2*n) = s₀ + ((n*(2*m):ℕ):Time) := by rw [tick]; congr 2; ring
  rw [e] at hp
  exact ⟨p,hp,g⟩

lemma pair_chance (h : Clocks P N) (c : Fin n × Bool) :
    P.real {ω | fieldOf (N ω) full ∈ pairTest s₀ m i k σ ξ c} =
      chance P N (m:Time) (ξ c.1) (σ c.1) k := by
  obtain ⟨j,e⟩ := c
  cases e
  · exact mirror_chance h _ _ _ _ _ _
  · exact block_chance h _ _ _ _ _ _

theorem slab_chance (h : Clocks P N) :
    P.real {ω | fieldOf (N ω) full ∈ slabTest s₀ m i k σ ξ n} =
      ∏ j : Fin n, chance P N (m:Time) (ξ j) (σ j) k ^ 2 := by
  let A : Fin n × Bool → Tag → Set Time := fun c _ =>
    Ioc (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time))
  have dis : ∀ p, Pairwise fun c c' => Disjoint (A c p) (A c' p) := by
    intro p c c' hne
    have key : ∀ a b : Fin n × Bool, order a < order b → Disjoint (A a p) (A b p) := by
      intro a b hab
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      have g : tick s₀ m (order a) + (m:Time) ≤ tick s₀ m (order b) := by
        rw [← tick_succ]; exact tick_mono s₀ m hab
      exact absurd (hv'.1.trans_le (hv.2.trans g)) (lt_irrefl _)
    rcases lt_trichotomy (order c) (order c') with g | g | g
    · exact key _ _ g
    · exact absurd (order_inj g) hne
    · exact (key _ _ g).symm
  have loc : ∀ c : Fin n × Bool, IsLocal (A c) (pairTest s₀ m i k σ ξ c) := fun c =>
    (pairTest_local c).mono fun _ _ hv => hv.2
  choose D hD e using loc
  have ind := ((freshRegions 1 Ω P N _ (AnchorTest.marked h)).2.1 _ A dis).2
  have mul := ind.measure_inter_preimage_eq_mul Finset.univ (sets := D) fun c _ => hD c
  have set₁ : {ω | fieldOf (N ω) full ∈ slabTest s₀ m i k σ ξ n} =
      ⋂ c ∈ (Finset.univ : Finset (Fin n × Bool)),
        (region (A c) ∘ fun ω => fieldOf (N ω) full) ⁻¹' D c := by
    ext ω
    simp only [slabTest, mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left]
    exact forall_congr' fun c => by rw [e c]; exact Iff.rfl
  have set₂ : ∀ c : Fin n × Bool,
      (P ((region (A c) ∘ fun ω => fieldOf (N ω) full) ⁻¹' D c)).toReal =
        chance P N (m:Time) (ξ c.1) (σ c.1) k := by
    intro c
    rw [← pair_chance (s₀ := s₀) (i := i) h c, e c]
    rfl
  rw [measureReal_def, set₁, mul, ENNReal.toReal_prod, Finset.prod_congr rfl fun c _ => set₂ c,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, sq]

end Return

end TetrominoDeposition.Sh.Upright.Gain
