/-
Le Chen. Pairs of blocks. In a slab of n pairs of blocks of m units the upper
block of the pair j goes from i to i + ξ_j and the lower one returns to i, each with reward
σ_j. The blocks are tests of disjoint slabs, so the chances multiply, and the paths join into
one path from i back to i. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnMove

@[expose] public section
noncomputable section

open Function Set MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Ring.Confined

namespace Return

theorem isLocal_iInter {ι : Type*} [Countable ι] {A : Tag → Set Time} {G : ι → Set ClockField}
    (h : ∀ i, IsLocal A (G i)) : IsLocal A (⋂ i, G i) := by
  choose D hD e using h
  exact ⟨⋂ i, D i,MeasurableSet.iInter hD,by rw [preimage_iInter]; exact iInter_congr e⟩

/-- The r-th time of the slab. -/
def tick (s₀ : Time) (m r : ℕ) : Time := s₀ + ((r*m : ℕ) : Time)

lemma tick_zero (s₀ : Time) (m : ℕ) : tick s₀ m 0 = s₀ := by simp [tick]

lemma tick_succ (s₀ : Time) (m r : ℕ) : tick s₀ m (r+1) = tick s₀ m r + (m:Time) := by
  simp only [tick, Nat.succ_mul, Nat.cast_add, add_assoc]

lemma tick_mono (s₀ : Time) (m : ℕ) {a b : ℕ} (h : a ≤ b) : tick s₀ m a ≤ tick s₀ m b := by
  have : ((a*m:ℕ):Time) ≤ ((b*m:ℕ):Time) := Nat.cast_le.2 (Nat.mul_le_mul_right m h)
  exact add_le_add_right this s₀

/-- The block of the pair j: the upper one for true, the lower one for false. -/
def order {n : ℕ} (c : Fin n × Bool) : ℕ := 2*c.1 + (if c.2 then 1 else 0)

lemma order_inj {n : ℕ} : Injective (order (n := n)) := by
  rintro ⟨a,c⟩ ⟨a',c'⟩ h
  have : (a:ℕ) = a' ∧ c = c' := by
    cases c <;> cases c' <;> simp [order] at h ⊢ <;> omega
  exact Prod.ext (Fin.ext this.1) this.2

lemma order_lt {n : ℕ} (c : Fin n × Bool) : order c + 1 ≤ 2*n := by
  have := c.1.2
  unfold order; split_ifs <;> omega

/-- The test of one block. -/
def pairTest (s₀ : Time) (m : ℕ) (i : ℤ) (k : ℕ) (σ : ℕ → ℕ) (ξ : ℕ → ℤ) {n : ℕ}
    (c : Fin n × Bool) : Set ClockField :=
  if c.2 then blockTest (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time)) i (i + ξ c.1)
    (σ c.1) k
  else mirrorTest (tick s₀ m (order c)) (tick s₀ m (order c) + (m:Time)) (i + ξ c.1) i (σ c.1) k

/-- The site at the top of a block. -/
def topSite (i : ℤ) (ξ : ℕ → ℤ) {n : ℕ} (c : Fin n × Bool) : ℤ := if c.2 then i else i + ξ c.1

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

/-! ### The path -/

variable {N₀ : Counts} {M : Bits}

lemma pair_path (hn : good N₀) (hr : good (reflectCounts N₀))
    (h : fieldOf N₀ M ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ)) (j : Fin n) :
    ∃ V, traceLine N₀ M (tick s₀ m (2*j)) (Ioc (tick s₀ m (2*j)) (tick s₀ m (2*(j+1)))) i i
      (2*(σ j:ℤ)) V ∧ ∀ v ∈ V, |v - i| ≤ 8*(k:ℤ) := by
  have hi := mem_iInter.1 h
  have up : fieldOf N₀ M ∈ blockTest (tick s₀ m (2*j+1)) (tick s₀ m (2*j+1) + (m:Time)) i
    (i + ξ j) (σ j) k := hi (j,true)
  have lo : fieldOf N₀ M ∈ mirrorTest (tick s₀ m (2*j)) (tick s₀ m (2*j) + (m:Time)) (i + ξ j) i
    (σ j) k := hi (j,false)
  obtain ⟨V,hV,nV⟩ := block_trace hn le_self_add up
  obtain ⟨U,hU,nU⟩ := mirror_trace hr le_self_add lo
  rw [← tick_succ] at hV hU
  have g := trace_join (tick_mono s₀ m (by omega)) (tick_mono s₀ m (by omega)) hV hU
  refine ⟨_,by rw [two_mul (σ j:ℤ)]; exact g,?_⟩
  rintro v (hv | hv)
  · have := nV v hv
    have : (0:ℤ) ≤ k := Int.natCast_nonneg k
    linarith
  · have a := nU v hv
    have b := hξ j j.2
    have c := abs_add_le (v - (i + ξ j)) (ξ j)
    rw [show v - (i + ξ j) + ξ j = v - i by ring] at c
    linarith

lemma slab_path (hn : good N₀) (hr : good (reflectCounts N₀))
    (h : fieldOf N₀ M ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ)) :
    ∀ p ≤ n, ∃ V, traceLine N₀ M s₀ (Ioc s₀ (tick s₀ m (2*p))) i i
      (∑ j ∈ Finset.range p, 2*(σ j:ℤ)) V ∧ ∀ v ∈ V, |v - i| ≤ 8*(k:ℤ) := by
  intro p
  induction p with
  | zero =>
    intro _
    refine ⟨{i},⟨[],.stop fun u hu => ?_,by ext; simp [Ring.Lift.seen, Ring.Lift.visits]⟩,?_⟩
    · rw [Nat.mul_zero, tick_zero] at hu
      exact absurd hu.1 (not_lt.2 hu.2)
    · rintro v rfl
      rw [sub_self, abs_zero]; positivity
  | succ p ih =>
    intro hp
    obtain ⟨V,hV,nV⟩ := ih (by omega)
    obtain ⟨U,hU,nU⟩ := pair_path hn hr h hξ ⟨p,by omega⟩
    have g := trace_join (le_self_add : s₀ ≤ tick s₀ m (2*p)) (tick_mono s₀ m
      (show 2*p ≤ 2*(p+1) by omega)) hU hV
    refine ⟨_,by rw [Finset.sum_range_succ]; exact g,?_⟩
    rintro v (hv | hv)
    · exact nU v hv
    · exact nV v hv

theorem slab_returns (hn : good N₀) (hr : good (reflectCounts N₀))
    (h : fieldOf N₀ M ∈ slabTest s₀ m i k σ ξ n) (hξ : ∀ j < n, |ξ j| ≤ 4*(k:ℤ)) {w : ℕ}
    (hw : 8*k+8 ≤ w) :
    Returns N₀ M s₀ ((n*(2*m):ℕ):Time) i w (∑ j ∈ Finset.range n, 2*(σ j:ℤ)) := by
  obtain ⟨V,hV,nV⟩ := slab_path hn hr h hξ n le_rfl
  have e : tick s₀ m (2*n) = s₀ + ((n*(2*m):ℕ):Time) := by rw [tick]; congr 2; ring
  rw [e] at hV
  refine returns_of_trace hV fun v hv => ?_
  have a : |v - i| ≤ (w:ℤ) := (nV v hv).trans (by exact_mod_cast (by omega : 8*k ≤ w))
  change |(v:ℝ) - i| ≤ w
  exact_mod_cast a

/-! ### The chance -/

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma pair_chance (h : MarkedClocks α P N B) (c : Fin n × Bool) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ pairTest s₀ m i k σ ξ c} =
      chance P N B (m:Time) (ξ c.1) (σ c.1) k := by
  obtain ⟨j,e⟩ := c
  cases e
  · exact mirror_chance h _ _ _ _ _ _
  · exact block_chance h _ _ _ _ _ _

theorem slab_chance (h : MarkedClocks α P N B) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ slabTest s₀ m i k σ ξ n} =
      ∏ j : Fin n, chance P N B (m:Time) (ξ j) (σ j) k ^ 2 := by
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
  have ind := ((freshRegions α Ω P N B h).2.1 _ A dis).2
  have mul := ind.measure_inter_preimage_eq_mul Finset.univ (sets := D) fun c _ => hD c
  have set₁ : {ω | fieldOf (N ω) (B ω) ∈ slabTest s₀ m i k σ ξ n} =
      ⋂ c ∈ (Finset.univ : Finset (Fin n × Bool)),
        (region (A c) ∘ fun ω => fieldOf (N ω) (B ω)) ⁻¹' D c := by
    ext ω
    simp only [slabTest, mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left]
    exact forall_congr' fun c => by rw [e c]; exact Iff.rfl
  have set₂ : ∀ c : Fin n × Bool,
      (P ((region (A c) ∘ fun ω => fieldOf (N ω) (B ω)) ⁻¹' D c)).toReal =
        chance P N B (m:Time) (ξ c.1) (σ c.1) k := by
    intro c
    rw [← pair_chance (s₀ := s₀) (i := i) h c, e c]
    rfl
  rw [measureReal_def, set₁, mul, ENNReal.toReal_prod, Finset.prod_congr rfl fun c _ => set₂ c,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, sq]

end Return

end TetrominoDeposition.Cell
