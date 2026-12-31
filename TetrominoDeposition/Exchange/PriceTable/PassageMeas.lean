/-
Le Chen. Measurable passage values on good clock sets. Part of the proofs of `Regular`.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs
public import TetrominoDeposition.Cell.PassageClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma wt_ne_bot {n : Counts} {b : Marks} {s t : Time} {z y q : ℤ}
    (hq : q ∈ weightsAt n b s t z y) : passage n b s t z y ≠ ⊥ := by
  rw [ne_eq, passage_bot]
  exact Set.ne_empty_iff_nonempty.mpr ⟨q, hq⟩

lemma int_le_unbot {n : Counts} {b : Marks} {s t : Time} {z y q : ℤ}
    (hn : good n) (hst : s ≤ t) (hq : q ∈ weightsAt n b s t z y) :
    q ≤ WithBot.unbotD 0 (passage n b s t z y) := by
  obtain ⟨qm, hqm, -⟩ := optimal_weight hn hst (wt_ne_bot hq)
  have hle : q ≤ qm := ((passage_coe hn hst).mp hqm).2 hq
  rw [hqm, WithBot.unbotD_coe]
  exact hle

lemma U_ev_of_passage {U : Flow ℝ} {n : Counts} {b : Marks} {s t : Time} {x y q : ℤ}
    (hn : good n) (hst : s ≤ t)
    (hmax : ∀ h : Profile ℝ, IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' routes n b s t y) (U n b s h t y))
    (hfin : {z : ℤ | passage n b s t z y ≠ ⊥}.Finite)
    (hq : passage n b s t x y = ↑q) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → U n b s (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ) := by
  have hmem_x : q ∈ weightsAt n b s t x y := ((passage_coe hn hst).mp hq).1
  obtain ⟨cs, hcs⟩ := hmem_x
  have htrip : (cs, x, q) ∈ routes n b s t y := hcs
  let pr : ℤ → ℝ := fun z => Int.cast (WithBot.unbotD 0 (passage n b s t z y))
  have hpr (z : ℤ) : pr z = Int.cast (WithBot.unbotD 0 (passage n b s t z y)) := rfl
  obtain ⟨B, hB⟩ := (hfin.image pr).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt (B - (q : ℝ))
  have hwt_le (p : List ℤ × ℤ × ℤ) (hp : p ∈ routes n b s t y) : (p.2.2 : ℝ) ≤ pr p.2.1 := by
    have h1 : p.2.2 ≤ WithBot.unbotD (0 : ℤ) (passage n b s t p.2.1 y) :=
      int_le_unbot hn hst (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
    rw [hpr]
    exact_mod_cast h1
  have hle_body : ∀ k : ℕ, K ≤ k → ∀ p : List ℤ × ℤ × ℤ, p ∈ routes n b s t y →
      (if p.2.1 = x then (0:ℝ) else -(k : ℝ)) + (p.2.2 : ℝ) ≤ (q : ℝ) := by
    intro k hk p hp
    have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hzZ : p.2.1 ∈ {z : ℤ | passage n b s t z y ≠ ⊥} :=
      wt_ne_bot (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
    have hpzB : pr p.2.1 ≤ B := hB (Set.mem_image_of_mem pr hzZ)
    have hpqB := (hwt_le p hp).trans hpzB
    by_cases hzx : p.2.1 = x
    · have hqx : p.2.2 ≤ q := by
        have h1 := int_le_unbot hn hst (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
        rw [hzx, hq, WithBot.unbotD_coe] at h1
        exact h1
      have hqxR : (p.2.2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqx
      simp only [hzx, ite_true]
      linarith
    · simp only [hzx, ite_false]
      linarith
  refine ⟨K, fun k hk => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp, heq⟩ := (hmax (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ))).1
    dsimp only at heq
    rw [← heq]
    exact hle_body k hk p hp
  · have hmem : (0 : ℝ) + (q : ℝ) ∈
        (fun p : List ℤ × ℤ × ℤ =>
          (if p.2.1 = x then (0:ℝ) else -(k : ℝ)) + (p.2.2 : ℝ)) '' routes n b s t y := by
      refine ⟨(cs, x, q), htrip, by simp⟩
    have hle := (hmax (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ))).2 hmem
    simpa using hle

lemma passage_eq_of_U_ev {U : Flow ℝ} {n : Counts} {b : Marks} {s t : Time} {x y q : ℤ}
    (hn : good n) (hst : s ≤ t)
    (hmax : ∀ h : Profile ℝ, IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' routes n b s t y) (U n b s h t y))
    (hfin : {z : ℤ | passage n b s t z y ≠ ⊥}.Finite)
    (hev : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → U n b s (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)) :
    passage n b s t x y = ↑q := by
  by_cases hpx : passage n b s t x y = ⊥
  · let pr : ℤ → ℝ := fun z => Int.cast (WithBot.unbotD 0 (passage n b s t z y))
    have hpr (z : ℤ) : pr z = Int.cast (WithBot.unbotD 0 (passage n b s t z y)) := rfl
    obtain ⟨B, hB⟩ := (hfin.image pr).bddAbove
    obtain ⟨K, hK⟩ := hev
    obtain ⟨m, hm⟩ := exists_nat_gt (max (K : ℝ) (B - (q : ℝ)))
    have hmK : K ≤ m := by
      have h1 : (K : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm.le
      exact_mod_cast h1
    have hmB : (m : ℝ) > B - (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have hlt : U n b s (fun z : ℤ => if z = x then (0:ℝ) else -(m : ℝ)) t y < (q : ℝ) := by
      obtain ⟨p, hp, heq⟩ := (hmax (fun z : ℤ => if z = x then (0:ℝ) else -(m : ℝ))).1
      dsimp only at heq
      have hzZ : p.2.1 ∈ {z : ℤ | passage n b s t z y ≠ ⊥} :=
        wt_ne_bot (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
      have hzneq : p.2.1 ≠ x := by
        intro hzx
        have hxfin : passage n b s t x y ≠ ⊥ := by
          rw [← hzx]
          exact wt_ne_bot (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
        exact hxfin hpx
      have hqB : pr p.2.1 ≤ B := hB (Set.mem_image_of_mem pr hzZ)
      have hpqB : (p.2.2 : ℝ) ≤ pr p.2.1 := by
        have h1 : p.2.2 ≤ WithBot.unbotD (0 : ℤ) (passage n b s t p.2.1 y) :=
          int_le_unbot hn hst (⟨p.1, hp⟩ : p.2.2 ∈ weightsAt n b s t p.2.1 y)
        rw [hpr]
        exact_mod_cast h1
      rw [← heq]
      simp only [hzneq, ite_false]
      linarith
    rw [hK m hmK] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨q', hq', -⟩ := optimal_weight hn hst hpx
    have hev' := U_ev_of_passage hn hst hmax hfin hq'
    obtain ⟨K1, hK1⟩ := hev
    obtain ⟨K2, hK2⟩ := hev'
    have h1 := hK1 (max K1 K2) (le_max_left _ _)
    have h2 := hK2 (max K1 K2) (le_max_right _ _)
    have hqq : q = q' := by exact_mod_cast (h1.symm.trans h2)
    rw [hq', hqq]

lemma marks_meas : Measurable (Cell.marks : Bits → Marks) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (Cell.cell)).comp (measurable_pi_apply i)

lemma stopped_meas (t : Time) :
    Measurable (fun p : Counts × Marks => Graphical.stopped p.1 p.2 t) := by
  unfold Graphical.stopped
  apply Measurable.prod
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro r
    exact (measurable_pi_apply (min r t)).comp ((measurable_pi_apply i).comp measurable_fst)
  · apply Measurable.of_eval
    intro p
    have hc : MeasurableSet {q : Counts × Marks | (p.2 : ℕ) < q.1 p.1 t} :=
      measurableSet_lt measurable_const
        ((measurable_pi_apply t).comp ((measurable_pi_apply p.1).comp measurable_fst))
    refine Measurable.ite hc ?_ measurable_const
    exact (measurable_pi_apply p).comp measurable_snd

lemma U_meas {Ω : Type*} [MeasurableSpace Ω] {U : Flow ℝ}
    (hC : Graphical.Causal U) {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (s t : Time) (y : ℤ) (h : Profile ℝ) :
    Measurable (fun ω => U (N ω) (Cell.marks (B ω)) s h t y) := by
  obtain ⟨read, hr, heq⟩ := hC s t y
  have hpair : Measurable (fun ω : Ω =>
      (Graphical.stopped (N ω) (Cell.marks (B ω)) t, h)) :=
    ((stopped_meas t).comp (hN.prodMk (marks_meas.comp hB))).prodMk measurable_const
  have he : (fun ω => U (N ω) (Cell.marks (B ω)) s h t y) = read ∘ (fun ω =>
      (Graphical.stopped (N ω) (Cell.marks (B ω)) t, h)) := by
    funext ω
    exact heq _ _ _
  rw [he]
  exact hr.comp hpair

/-- The `U`-eventual-level set for one integer value `q`. -/
def levSet (U : Flow ℝ) (N : Ω → Counts) (B : Ω → Bits) (s t : Time) (x y : ℤ) (q : ℤ) : Set Ω :=
  {ω | ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    U (N ω) (Cell.marks (B ω)) s (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)}

lemma levSet_meas {Ω : Type*} [MeasurableSpace Ω] {U : Flow ℝ}
    (hC : Graphical.Causal U) {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {s t : Time} (x y q : ℤ) :
    MeasurableSet (levSet U N B s t x y q) := by
  have hUm (k : ℕ) : Measurable (fun ω => U (N ω) (Cell.marks (B ω)) s
      (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y) :=
    U_meas hC hN hB s t y _
  have heq : levSet U N B s t x y q =
      ⋃ K : ℕ, ⋂ k : ℕ, {ω | K ≤ k → U (N ω) (Cell.marks (B ω)) s
        (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)} := by
    ext ω
    simp [levSet, Set.mem_iUnion, Set.mem_iInter]
  rw [heq]
  apply MeasurableSet.iUnion
  intro K
  apply MeasurableSet.iInter
  intro k
  by_cases hk : K ≤ k
  · have hset : {ω | K ≤ k → U (N ω) (Cell.marks (B ω)) s
        (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)} =
        {ω | U (N ω) (Cell.marks (B ω)) s
          (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)} := by
      ext ω
      simp [hk]
    rw [hset]
    exact (measurableSet_singleton (q : ℝ)).preimage (hUm k)
  · have hset : {ω | K ≤ k → U (N ω) (Cell.marks (B ω)) s
        (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)} = Set.univ := by
      ext ω
      simp [hk]
    rw [hset]
    exact MeasurableSet.univ

lemma U_ev_iff_passage {n : Counts} {b : Bits} {s t : Time} {x y q : ℤ} {U : Flow ℝ}
    (hn : good n) (hst : s ≤ t)
    (hmax : ∀ h : Profile ℝ, IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' routes n (Cell.marks b) s t y)
      (U n (Cell.marks b) s h t y))
    (hfin : {z : ℤ | passage n (Cell.marks b) s t z y ≠ ⊥}.Finite) :
    (∃ K : ℕ, ∀ k : ℕ, K ≤ k → U n (Cell.marks b) s
      (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)) ↔
      passage n (Cell.marks b) s t x y = ↑q :=
  ⟨passage_eq_of_U_ev hn hst hmax hfin, U_ev_of_passage hn hst hmax hfin⟩

lemma passage_bot_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {s t : Time} (hst : s ≤ t) (x y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥} := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  have heq : {ω | ω ∈ S ∧ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥} =
      S ∩ ⋂ q : ℤ, (levSet U N B s t x y q)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨hωS, hbot⟩
      refine ⟨hωS, fun q hq => ?_⟩
      have hlev := levSet U N B s t x y q
      have hiff : ω ∈ levSet U N B s t x y q ↔
          passage (N ω) (Cell.marks (B ω)) s t x y = ↑q := by
        obtain ⟨hfin, -, -, hmax, -⟩ := (hU (N ω) (hg ω hωS) (Cell.marks (B ω))).2 s t hst y
        exact U_ev_iff_passage (hg ω hωS) hst hmax hfin
      rw [hiff] at hq
      rw [hq] at hbot
      exact WithBot.coe_ne_bot hbot
    · rintro ⟨hωS, hall⟩
      refine ⟨hωS, ?_⟩
      by_contra hne
      obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp hne
      have hiff : ω ∈ levSet U N B s t x y q ↔
          passage (N ω) (Cell.marks (B ω)) s t x y = ↑q := by
        obtain ⟨hfin, -, -, hmax, -⟩ := (hU (N ω) (hg ω hωS) (Cell.marks (B ω))).2 s t hst y
        exact U_ev_iff_passage (hg ω hωS) hst hmax hfin
      exact (hall q) (hiff.mpr hq.symm)
  rw [heq]
  exact hS.inter (MeasurableSet.iInter fun q => (levSet_meas hC hN hB x y q).compl)

/-- Real-valued measurable version of the passage reward (unbotD 0) on S. -/
def prSurr (N : Ω → Counts) (B : Ω → Bits) (s t : Time) (x y : ℤ) (S : Set Ω) (ω : Ω) : ℝ :=
  if ω ∈ S then Int.cast (WithBot.unbotD 0 (passage (N ω) (Cell.marks (B ω)) s t x y)) else 0

lemma mem_ite_set {p : Prop} [Decidable p] (A : Set Ω) (ω : Ω) :
    (ω ∈ (if p then A else ∅) ↔ p ∧ ω ∈ A) := by
  by_cases h : p <;> simp [h]

lemma prSurr_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {s t : Time} (hst : s ≤ t) (x y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    Measurable (prSurr N B s t x y S) := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  have hlev (q : ℤ) : MeasurableSet (S ∩ levSet U N B s t x y q) :=
    hS.inter (levSet_meas hC hN hB x y q)
  have hiff (q : ℤ) (ω : Ω) (hωS : ω ∈ S) :
      ω ∈ levSet U N B s t x y q ↔ passage (N ω) (Cell.marks (B ω)) s t x y = ↑q := by
    obtain ⟨hfin, -, -, hmax, -⟩ := (hU (N ω) (hg ω hωS) (Cell.marks (B ω))).2 s t hst y
    exact U_ev_iff_passage (hg ω hωS) hst hmax hfin
  have hpbM : MeasurableSet {ω | ω ∈ S ∧ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥} :=
    passage_bot_meas hN hB hst x y hS hg
  apply measurable_of_Iio
  intro c
  let D0 : Set Ω := {ω | ω ∈ S ∧ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥}
  let D1 : ℤ → Set Ω := fun q => S ∩ levSet U N B s t x y q
  have hset : prSurr N B s t x y S ⁻¹' Iio c =
      ((if (0:ℝ) < c then D0 else ∅) ∪ (if (0:ℝ) < c then Sᶜ else ∅)) ∪
      ⋃ q : ℤ, (if (q : ℝ) < c then D1 q else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, mem_ite_set]
    by_cases hωS : ω ∈ S
    · have hD0 : (ω ∈ D0 ↔ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥) :=
        ⟨fun h => h.2, fun h => ⟨hωS, h⟩⟩
      have hD1 : ∀ q : ℤ, (ω ∈ D1 q ↔ passage (N ω) (Cell.marks (B ω)) s t x y = ↑q) :=
        fun q => ⟨fun h => (hiff q ω hωS).mp h.2, fun h => ⟨hωS, (hiff q ω hωS).mpr h⟩⟩
      by_cases hbot : passage (N ω) (Cell.marks (B ω)) s t x y = ⊥
      · have hpr : prSurr N B s t x y S ω = 0 := by simp [prSurr, hωS, hbot]
        rw [hpr]
        constructor
        · intro hc
          exact Or.inl (Or.inl ⟨hc, hD0.mpr hbot⟩)
        · rintro ((⟨hc, -⟩ | ⟨_, hns⟩) | ⟨q, -, hqmem⟩)
          · exact hc
          · exact (hns hωS).elim
          · have hqval : passage (N ω) (Cell.marks (B ω)) s t x y = ↑q := (hD1 q).mp hqmem
            rw [hbot] at hqval
            exact (WithBot.coe_ne_bot hqval.symm).elim
      · obtain ⟨q0, hq0⟩ := WithBot.ne_bot_iff_exists.mp hbot
        have hq0' : passage (N ω) (Cell.marks (B ω)) s t x y = ↑q0 := hq0.symm
        have hpr : prSurr N B s t x y S ω = (q0 : ℝ) := by simp [prSurr, hωS, hq0']
        rw [hpr]
        constructor
        · intro hlt
          exact Or.inr ⟨q0, hlt, (hD1 q0).mpr hq0'⟩
        · rintro ((⟨-, hD0m⟩ | ⟨_, hns⟩) | ⟨q, hqc, hqmem⟩)
          · exact (hbot ((hD0).mp hD0m)).elim
          · exact (hns hωS).elim
          · have hqeq : passage (N ω) (Cell.marks (B ω)) s t x y = ↑q := (hD1 q).mp hqmem
            rw [hq0'] at hqeq
            have hqq : q0 = q := by exact_mod_cast hqeq
            rw [← hqq] at hqc
            exact hqc
    · have hpr : prSurr N B s t x y S ω = 0 := by simp [prSurr, hωS]
      rw [hpr]
      constructor
      · intro hc
        exact Or.inl (Or.inr ⟨hc, hωS⟩)
      · rintro ((⟨hc, -⟩ | ⟨hc, -⟩) | ⟨q, -, hqmem⟩)
        · exact hc
        · exact hc
        · exact (hωS (by exact hqmem.1)).elim
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · by_cases hc : (0:ℝ) < c <;> simp [hc, D0, hpbM]
  · by_cases hc : (0:ℝ) < c <;> simp [hc, hS.compl]
  · apply MeasurableSet.iUnion
    intro q
    by_cases hqc : (q : ℝ) < c
    · simpa [hqc, D1] using hlev q
    · simp [hqc]

end TetrominoDeposition.Exchange.PriceTable
