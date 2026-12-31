/-
Le Chen. Proof of the count of nested sequences of centres, and its form at the
dyadic radii. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsNestedTarget
public import TetrominoDeposition.Shells.Variables.Frequency
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange.NestedChains

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Finset ℕ} {d : ℕ}
  {c q : ℝ} {centres : ℕ → Finset A} {first : ℕ → A → Ω → ℝ≥0∞}
  {child : ℕ → A → ℕ → A → Ω → ℝ≥0∞} {Out : ℕ → A → (Ω → ℝ≥0∞) → Prop}

/-- The scales of l, in this order, have centres passing the child tests one after
another, from the centre a at the scale j. -/
def Path (centres : ℕ → Finset A) (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) :
    List ℕ → ℕ → A → Ω → Prop
  | [], _, _, _ => True
  | i :: l, j, a, ω => ∃ b ∈ centres i, 1 ≤ child j a i b ω ∧ Path centres child l i b ω

/-- One factor q for each step of a chain, with any weight read outside its start. -/
lemma path_le (h : Nested μ D d c q centres first child Out) (l : List ℕ) :
    ∀ j a g, (j :: l).Pairwise (fun j i => i + d ≤ j) → (∀ i ∈ j :: l, i ∈ D) →
      a ∈ centres j → Measurable g → Out j a g →
      μ {ω | 1 ≤ g ω ∧ Path centres child l j a ω} ≤
        ENNReal.ofReal q ^ l.length * ∫⁻ ω, g ω ∂μ := by
  induction l with
  | nil =>
    intro j a g _ _ _ hg _
    simpa [Path] using mul_meas_ge_le_lintegral hg 1
  | cons i l ih =>
    intro j a g hp hD ha hg ho
    have hj := hD j (by simp)
    have hi := hD i (by simp)
    rw [List.pairwise_cons] at hp
    have hij := hp.1 i (by simp)
    have hs : {ω | 1 ≤ g ω ∧ Path centres child (i :: l) j a ω} ⊆
        ⋃ b ∈ centres i, {ω | 1 ≤ (g * child j a i b) ω ∧ Path centres child l i b ω} := by
      rintro ω ⟨h1,b,hb,h2,h3⟩
      simp only [mem_iUnion]
      exact ⟨b,hb,one_le_mul h1 h2,h3⟩
    calc _ ≤ ∑ b ∈ centres i,
          μ {ω | 1 ≤ (g * child j a i b) ω ∧ Path centres child l i b ω} :=
          (measure_mono hs).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ b ∈ centres i,
          ENNReal.ofReal q ^ l.length * ∫⁻ ω, (g * child j a i b) ω ∂μ :=
          Finset.sum_le_sum fun b hb => ih i b _ hp.2 (fun k hk => hD k (by simp [hk])) hb
            (hg.mul (h.child_meas _ _ _ _)) (h.child_out j hj i hi hij a ha b hb g hg ho)
      _ ≤ ENNReal.ofReal q ^ l.length * (ENNReal.ofReal q * ∫⁻ ω, g ω ∂μ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_right (h.child_sum j hj i hi hij a ha g hg ho) _
      _ = _ := by rw [List.length_cons,pow_succ,mul_assoc]

omit [MeasurableSpace Ω] in
lemma seen_path {a : ℕ → A} {ω : Ω} (l : List ℕ) :
    ∀ j, (j :: l).Pairwise (fun j i => i + d ≤ j) →
      (∀ k ∈ j :: l, a k ∈ centres k ∧ ∀ i ∈ l, i + d ≤ k → 1 ≤ child k (a k) i (a i) ω) →
      Path centres child l j (a j) ω := by
  induction l with
  | nil => intro _ _ _; trivial
  | cons i l ih =>
    intro j hp hs
    rw [List.pairwise_cons] at hp
    exact ⟨a i,(hs i (by simp)).1,(hs j (by simp)).2 i (by simp) (hp.1 i (by simp)),
      ih i hp.2 fun k hk => ⟨(hs k (List.mem_cons_of_mem _ hk)).1,
        fun k' hk' => (hs k (List.mem_cons_of_mem _ hk)).2 k' (List.mem_cons_of_mem _ hk')⟩⟩

/-- The chains through all scales of one list, from the largest scale down. -/
lemma list_le (h : Nested μ D d c q centres first child Out) (j : ℕ) (l : List ℕ)
    (hp : (j :: l).Pairwise fun j i => i + d ≤ j) (hD : ∀ i ∈ j :: l, i ∈ D)
    {B : Finset ℕ} (hB : ∀ i, i ∈ B ↔ i ∈ j :: l) :
    μ {ω | Seen d centres first child B ω} ≤
      ENNReal.ofReal q ^ l.length * ENNReal.ofReal c := by
  have hj := hD j (by simp)
  have hs : {ω | Seen d centres first child B ω} ⊆
      ⋃ a ∈ centres j, {ω | 1 ≤ first j a ω ∧ Path centres child l j a ω} := by
    rintro ω ⟨a,ha⟩
    have h1 := ha j ((hB j).mpr (by simp))
    simp only [mem_iUnion]
    refine ⟨a j,h1.1,h1.2.1,seen_path l j hp fun k hk => ?_⟩
    have h2 := ha k ((hB k).mpr hk)
    exact ⟨h2.1,fun i hi => h2.2.2 i ((hB i).mpr (List.mem_cons_of_mem _ hi))⟩
  calc _ ≤ ∑ a ∈ centres j, μ {ω | 1 ≤ first j a ω ∧ Path centres child l j a ω} :=
        (measure_mono hs).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ a ∈ centres j, ENNReal.ofReal q ^ l.length * ∫⁻ ω, first j a ω ∂μ :=
        Finset.sum_le_sum fun a ha =>
          path_le h l j a _ hp hD ha (h.first_meas _ _) (h.first_out j hj a ha)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (h.first_sum j hj) _

/-- A nonempty set of scales in one residue class. -/
lemma class_le (h : Nested μ D d c q centres first child Out) {B : Finset ℕ} {k : ℕ}
    (hD : B ⊆ D) (hk : ∀ j ∈ B, j % d = k) (hB : B.Nonempty) :
    μ {ω | Seen d centres first child B ω} ≤
      ENNReal.ofReal q ^ (B.card - 1) * ENNReal.ofReal c := by
  have hp : (B.sort (· ≥ ·)).Pairwise fun j i => i + d ≤ j := by
    refine (B.sortedGT_sort).pairwise.imp_of_mem ?_
    intro j i hj hi hij
    have e : i ≡ j [MOD d] :=
      (hk i ((Finset.mem_sort _).mp hi)).trans (hk j ((Finset.mem_sort _).mp hj)).symm
    exact e.add_le_of_lt hij
  have hl := B.length_sort (· ≥ ·)
  have hm : ∀ i, i ∈ B ↔ i ∈ B.sort (· ≥ ·) := fun i => (Finset.mem_sort _).symm
  cases e : B.sort (· ≥ ·) with
  | nil => rw [e] at hl; simp at hl; exact absurd hl.symm hB.card_ne_zero
  | cons j l =>
    rw [e] at hp hl hm
    rw [← hl,List.length_cons,Nat.add_sub_cancel]
    exact list_le h j l hp (fun i hi => hD ((hm i).mpr hi)) hm

omit [MeasurableSpace Ω] in
lemma seen_mono {B B' : Finset ℕ} (hB : B' ⊆ B) {ω : Ω}
    (h : Seen d centres first child B ω) : Seen d centres first child B' ω := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun j hj => ⟨(ha j (hB hj)).1,(ha j (hB hj)).2.1,
    fun i hi => (ha j (hB hj)).2.2 i (hB hi)⟩⟩

/-- A residue class has at most |D|/d + 1 members in an interval D. -/
lemma class_card {m M k : ℕ} (hd : 0 < d) :
    (((Finset.Ico m M).filter fun j => j % d = k).card : ℝ) ≤
      ((Finset.Ico m M).card : ℝ) / d + 1 := by
  have h1 : ((Finset.Ico m M).filter fun j => j % d = k).card ≤ (M-m)/d + 1 := by
    rw [← Finset.card_range ((M-m)/d+1)]
    refine Finset.card_le_card_of_injOn (fun j => (j-m)/d) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter,Finset.mem_Ico,mem_ofPred_eq] at hj
      simp only [Finset.coe_range,mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · have key : ∀ i j, m ≤ i → i % d = j % d → i < j → (i-m)/d ≠ (j-m)/d := by
        intro i j hi e hij
        have h2 : i + d ≤ j := Nat.ModEq.add_le_of_lt e hij
        have h3 : (i-m+d)/d ≤ (j-m)/d := Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ hd] at h3
        omega
      intro i hi j hj e
      simp only [Finset.coe_filter,Finset.mem_Ico,mem_ofPred_eq] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (key i j hi.1.1 (hi.2.trans hj.2.symm) h)
      · exact h
      · exact absurd e.symm (key j i hj.1.1 (hj.2.trans hi.2.symm) h)
  rw [Nat.card_Ico]
  calc _ ≤ (((M-m)/d + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by push_cast; exact add_le_add_left Nat.cast_div_le _

/-- Some class holds its share of a set B. -/
lemma share {B : Finset ℕ} {x : ℝ} (hd : 0 < d) (h : x < (B.card : ℝ)) :
    ∃ k ∈ Finset.range d, x / d < ((B.filter fun j => j % d = k).card : ℝ) := by
  by_contra! hc
  have h1 := Finset.card_eq_sum_card_fiberwise (s := B) (t := Finset.range d)
    (f := fun j => j % d) fun j _ => by simpa using Nat.mod_lt j hd
  have h2 : (B.card : ℝ) ≤ ∑ _k ∈ Finset.range d, x / d := by
    rw [h1]; push_cast
    exact Finset.sum_le_sum hc
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hd'] at h2
  linarith

end TetrominoDeposition.Exchange.NestedChains

namespace TetrominoDeposition.Exchange

open NestedChains

theorem nestedCount.{u,w} : NestedCount.{u,w} := by
  classical
  intro Ω A _ μ m M d c q ε centres first child Out hd hc hq hq1 hε D h
  set x : ℝ := (D.card : ℝ) / d with hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ x := by positivity
  let K := fun k => D.filter fun j => j % d = k
  let 𝓑 := fun k => (K k).powerset.filter fun B => ε * x < (B.card : ℝ)
  have hs : {ω | ∃ B ⊆ D, ε * (D.card : ℝ) < (B.card : ℝ) ∧ Seen d centres first child B ω} ⊆
      ⋃ k ∈ Finset.range d, ⋃ B ∈ 𝓑 k, {ω | Seen d centres first child B ω} := by
    rintro ω ⟨B,hB,hb,hω⟩
    obtain ⟨k,hk,hs⟩ := share hd hb
    simp only [mem_iUnion]
    refine ⟨k,hk,B.filter fun j => j % d = k,?_,seen_mono (Finset.filter_subset _ _) hω⟩
    simp only [𝓑,K,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨Finset.filter_subset_filter _ hB,by rwa [hx,← mul_div_assoc]⟩
  have hone : ∀ k, ∀ B ∈ 𝓑 k, μ {ω | Seen d centres first child B ω} ≤
      ENNReal.ofReal (q ^ (ε*x-1) * c) := by
    intro k B hB
    simp only [𝓑,K,Finset.mem_filter,Finset.mem_powerset] at hB
    have hn : 0 < (B.card : ℝ) := lt_of_le_of_lt (by positivity) hB.2
    have hn' : 0 < B.card := by exact_mod_cast hn
    refine (class_le h (hB.1.trans (Finset.filter_subset _ _))
      (fun j hj => (Finset.mem_filter.mp (hB.1 hj)).2) (Finset.card_pos.mp hn')).trans ?_
    rw [← ENNReal.ofReal_pow hq.le,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hq hq1 ?_
    rw [Nat.cast_sub hn',Nat.cast_one]
    linarith [hB.2]
  have hcard : ∀ k, ((𝓑 k).card : ℝ) ≤ 2 * 2 ^ x := by
    intro k
    have h1 : (𝓑 k).card ≤ 2 ^ (K k).card := by
      rw [← Finset.card_powerset]; exact Finset.card_filter_le _ _
    calc ((𝓑 k).card : ℝ) ≤ (2:ℝ) ^ ((K k).card : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast h1
      _ ≤ (2:ℝ) ^ (x+1) := Real.rpow_le_rpow_of_exponent_le one_le_two (class_card hd)
      _ = 2 * 2 ^ x := by rw [Real.rpow_add two_pos,Real.rpow_one,mul_comm]
  have hy : 0 ≤ q ^ (ε*x-1) * c := by positivity
  calc _ ≤ ∑ k ∈ Finset.range d, ∑ B ∈ 𝓑 k, μ {ω | Seen d centres first child B ω} :=
        (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ k ∈ Finset.range d, ∑ _B ∈ 𝓑 k, ENNReal.ofReal (q ^ (ε*x-1) * c) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum (hone k)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range d, ((𝓑 k).card : ℝ) * (q ^ (ε*x-1) * c)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ ∑ _k ∈ Finset.range d, 2 * 2 ^ x * (q ^ (ε*x-1) * c) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcard k) hy
          _ = _ := by
              rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
                Real.mul_rpow zero_le_two (Real.rpow_nonneg hq.le _),← Real.rpow_mul hq.le,
                Real.rpow_sub_one hq.ne']
              ring

open Shells.Variables (indices)

/-- The number of dyadic radii between n^e and n^e'. -/
lemma indices_card {e e' : ℝ} {n : ℕ} (he : 0 ≤ e) :
    (e'-e) * (Real.log n / Real.log 2) - 1 ≤ ((indices e e' n).card : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h1 : (⌈e * Real.log n / Real.log 2⌉₊ : ℝ) < e * Real.log n / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h3 := Nat.lt_floor_add_one (e' * Real.log n / Real.log 2)
  have h4 : ((⌊e' * Real.log n / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤
      ((indices e e' n).card : ℝ) + ⌈e * Real.log n / Real.log 2⌉₊ := by
    rw [indices,Nat.card_Ico]
    have := le_tsub_add (a := ⌈e * Real.log n / Real.log 2⌉₊)
      (b := ⌊e' * Real.log n / Real.log 2⌋₊ + 1)
    exact_mod_cast this
  push_cast at h4
  have h5 : (e'-e) * (Real.log n / Real.log 2) =
      e' * Real.log n / Real.log 2 - e * Real.log n / Real.log 2 := by ring
  linarith

/-- The count at the dyadic radii between n^e and n^e'. The factor q is chosen after
ε, before the separation d. Then K and κ serve all models and all n. -/
theorem nestedPower.{u,w} (ε : ℝ) (hε : 0 < ε) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
    ∀ (c : ℝ) (d : ℕ) (e e' : ℝ), 0 ≤ c → 0 < d → 0 ≤ e → e < e' →
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (Ω : Type u) (A : Type w) [MeasurableSpace Ω] (μ : Measure Ω)
      (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
      (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (Out : ℕ → A → (Ω → ℝ≥0∞) → Prop),
      Nested μ (indices e e' n) d c q centres first child Out →
      μ {ω | ∃ B ⊆ indices e e' n, ε * ((indices e e' n).card : ℝ) < (B.card : ℝ) ∧
        Seen d centres first child B ω} ≤ ENNReal.ofReal (K * (n:ℝ) ^ (-κ)) := by
  refine ⟨(1/4) ^ ε⁻¹,by positivity,
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity),?_⟩
  set q : ℝ := (1/4) ^ ε⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hqε : 2 * q ^ ε = (2:ℝ)⁻¹ := by
    rw [hq,← Real.rpow_mul (by norm_num),inv_mul_cancel₀ hε.ne',Real.rpow_one]; norm_num
  intro c d e e' hc hd he hee
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨4*d*c*q⁻¹+1,(e'-e)/d,by positivity,div_pos (sub_pos.mpr hee) hd',?_⟩
  intro n hn Ω A _ μ centres first child Out h
  refine (nestedCount Ω A μ _ _ d c q ε centres first child Out hd hc hq0 hq1 hε h).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : (2:ℝ) ^ (-((e'-e) * (Real.log n / Real.log 2) / d)) = (n:ℝ) ^ (-((e'-e)/d)) := by
    rw [Real.rpow_def_of_pos two_pos,Real.rpow_def_of_pos hn0]
    congr 1
    field_simp
  have key : (2 * q ^ ε) ^ (((indices e e' n).card : ℝ) / d) ≤
      2 * (n:ℝ) ^ (-((e'-e)/d)) := by
    rw [hqε,Real.inv_rpow two_pos.le,← Real.rpow_neg two_pos.le,← hp]
    calc (2:ℝ) ^ (-(((indices e e' n).card : ℝ) / d)) ≤
          2 ^ (1 + -((e'-e) * (Real.log n / Real.log 2) / d)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h3 := div_le_div_of_nonneg_right (indices_card (e' := e') (n := n) he) hd'.le
          rw [sub_div] at h3
          have h4 : 1 / (d:ℝ) ≤ 1 := (div_le_one hd').mpr hd1
          linarith
      _ = _ := by rw [Real.rpow_add two_pos,Real.rpow_one]
  have h0 : 0 ≤ (n:ℝ) ^ (-((e'-e)/d)) := by positivity
  calc _ ≤ 2 * d * c * q⁻¹ * (2 * (n:ℝ) ^ (-((e'-e)/d))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ _ := by linarith [show 2 * d * c * q⁻¹ * (2 * (n:ℝ) ^ (-((e'-e)/d))) =
        4*d*c*q⁻¹ * (n:ℝ) ^ (-((e'-e)/d)) by ring]

end TetrominoDeposition.Exchange
