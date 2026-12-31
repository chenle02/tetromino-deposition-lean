/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Grid
public import TetrominoDeposition.Sh.UprightFree.Reader
public import TetrominoDeposition.Sh.UprightFree.Restart
public import TetrominoDeposition.Sh.UprightFree.First

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

open Cell (spent elapsed)

variable {S : Scales} {s v b : ℝ} {z i j : ℤ} {e : Time}

/-- The search at l may use *every* end cut at a later backward age. -/
def Found (S : Scales) (v s : ℝ) (z i j : ℤ) (b : ℝ) {e : Time} (l : Grid e s)
    (n : Counts) : Prop :=
  ∃ r : Grid e s, l.val < r.val ∧ Hit S v s z i j l.val r.val b n

lemma found_reader (S : Scales) (v s : ℝ) (z i j : ℤ) (b : ℝ) (l : Grid e s) :
    ∃ A : Set Counts, MeasurableSet A ∧
      ∀ n, regular n → (n ∈ A ↔ Found S v s z i j b l n) := by
  choose A hm ha using fun r : Grid e s => event_reader S v s z i j l.val r.val b
  refine ⟨⋃ r : Grid e s, {n : Counts | l.val < r.val} ∩ A r,
    MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter (hm r),fun n hn => ?_⟩
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,fun r => ha r n hn,Found]

lemma found_spent {n : Counts} (hn : regular n) {t : Time} {l : Grid e s} (ht : clock l ≤ t) :
    Found S v s z i j b l (spent t n) ↔ Found S v s z i j b l n := by
  have hm : regular (spent t n) :=
    Cell.PhysicalModulus.regular_stopped hn (Cell.marks full) t
  have h (x : ℤ) (u : Time) (hu : u ≤ clock l) : ring (spent t n) x u ↔ ring n x u :=
    Cell.PhysicalModulus.stopped_ring_iff n (Cell.marks full) t u x (hu.trans ht)
  constructor <;> rintro ⟨r,hlr,hp⟩
  · exact ⟨r,hlr,same_hit hm hn hlr (fun x u _ => h x u) hp⟩
  · exact ⟨r,hlr,same_hit hn hm hlr (fun x u _ hu => (h x u hu).symm) hp⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- At the first successful start in a finite search the bridge
event on the resumed clocks still costs at most a factor two. -/
lemma first_charge (h : Clocks P N) {A F : Set Counts}
    (hm : MeasurableSet A) (hf : MeasurableSet F) (t : Time)
    (ha : ∀ n, regular n → (spent t n ∈ A ↔ n ∈ A))
    (hhalf : 1/2 ≤ P.real ((elapsed t ∘ N) ⁻¹' F)) :
    P (N ⁻¹' A) ≤ 2 * P ((N ⁻¹' A) ∩ ((elapsed t ∘ N) ⁻¹' F)) := by
  have he : (spent t ∘ N) ⁻¹' A =ᵐ[P] N ⁻¹' A := by
    filter_upwards [regular_ae h] with ω hω
    exact ha _ hω
  have hi := (split h t).1.measure_inter_preimage_eq_mul _ _ hm hf
  have hsub : ((spent t ∘ N) ⁻¹' A ∩ ((elapsed t ∘ N) ⁻¹' F)) =ᵐ[P]
      (N ⁻¹' A ∩ ((elapsed t ∘ N) ⁻¹' F)) := by
    filter_upwards [he] with ω hω
    exact and_congr hω Iff.rfl
  rw [measure_congr he,measure_congr hsub] at hi
  have h₀ : ENNReal.ofReal (1/2) ≤ P ((elapsed t ∘ N) ⁻¹' F) :=
    (ENNReal.ofReal_le_ofReal hhalf).trans ENNReal.ofReal_toReal_le
  rw [hi,mul_left_comm]
  exact le_mul_of_one_le_right' ((show (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1/2) by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num).trans_le
      (mul_le_mul_right h₀ _))

/-- No stopping-time theorem at a random layer is required. The
finite searches are run in increasing physical time, so every test
used to choose the first success is read from the same spent clocks. -/
lemma search (h : Clocks P N) (F : Grid e s → Set Counts)
    (hf : ∀ l, MeasurableSet (F l))
    (hhalf : ∀ l, 1/2 ≤ P.real ((elapsed (clock l) ∘ N) ⁻¹' F l))
    {A : Set Ω} (hsub : ∀ l : Grid e s, ∀ᵐ ω ∂P,
      Found S v s z i j b l (N ω) → elapsed (clock l) (N ω) ∈ F l → ω ∈ A) :
    P {ω | SomeHit S v e s z i j b (N ω)} ≤ 2 * P A := by
  classical
  choose E hm he using fun l : Grid e s => found_reader S v s z i j b l
  let : Countable (OrderDual (Grid e s)) := inferInstanceAs (Countable (Grid e s))
  let U : OrderDual (Grid e s) → Set Ω := fun l => N ⁻¹' E l
  let V : OrderDual (Grid e s) → Set Ω := fun l => (elapsed (clock l) ∘ N) ⁻¹' F l
  have reg := regular_ae h
  have hu : {ω | SomeHit S v e s z i j b (N ω)} ≤ᵐ[P] ⋃ l, U l := by
    filter_upwards [reg] with ω hω hh
    obtain ⟨l,hl⟩ := hh
    exact mem_iUnion.mpr ⟨l,(he l _ hω).mpr hl⟩
  refine (measure_mono_ae hu).trans (first_bound (E := U) (F := V)
    (fun l => h.1 (hm l)) (fun l => (Cell.elapsed_meas _ |>.comp h.1) (hf l)) ?_ ?_)
  · intro l J hJ
    let D := E l \ ⋃ k ∈ J, E k
    have hD : MeasurableSet D := (hm l).diff (J.measurableSet_biUnion fun k _ => hm k)
    have eD : U l \ ⋃ k ∈ J, U k = N ⁻¹' D := by
      simp only [U,D,preimage_sdiff,preimage_iUnion]
    rw [eD]
    refine first_charge h hD (hf l) (clock l) ?_ (hhalf l)
    intro n hn
    have hn' : regular (spent (clock l) n) :=
      Cell.PhysicalModulus.regular_stopped hn (Cell.marks full) _
    have hEq (k : Grid e s) (hk : clock k ≤ clock l) :
        spent (clock l) n ∈ E k ↔ n ∈ E k :=
      (he k _ hn').trans ((found_spent hn hk).trans (he k _ hn).symm)
    simp only [D,Set.mem_sdiff,mem_iUnion,hEq l le_rfl]
    exact and_congr Iff.rfl (not_congr (exists_congr fun k => exists_congr fun hk =>
      hEq k (clock_anti (show l.val ≤ k.val from le_of_lt (show l.val < k.val from hJ k hk)))))
  · intro l
    filter_upwards [reg,hsub l] with ω hω hs hUV
    exact hs ((he l _ hω).mp hUV.1) hUV.2

end TetrominoDeposition.Sh.Upright.A2
