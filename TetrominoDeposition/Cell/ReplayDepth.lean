/-
Le Chen. Redraw proof: the redrawn field agrees with the old one outside the box, and the
depth test of a box as a local test of the field. Book, Chapter 15 (search depth).
-/
module

public import TetrominoDeposition.Cell.ReplayContact
public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

open scoped Classical

variable {S₀ : Set ℤ} {a r s : Time} {x y z : ClockField}

/-! ### The redrawn field outside the box -/

lemma redraw_before (har : a ≤ r) (h0 : ∀ p, x p 0 = 0) (y : ClockField) (p : Tag) {τ : Time}
    (hτ : τ ≤ a) : redraw S₀ a r x y p τ = x p τ := by
  by_cases hp : p.1 ∈ S₀
  · rw [redraw_on har (h0 p) hp, min_eq_left hτ, min_eq_left (hτ.trans har), max_eq_left hτ,
      max_eq_right (hτ.trans har)]
    simp
  · exact redraw_off (h0 p) hp y τ

lemma redraw_later (har : a ≤ r) (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (y : ClockField)
    (hrs : r ≤ s) :
    restart (fun _ => s) (redraw S₀ a r x y) = restart (fun _ => s) x := by
  funext p τ
  simp only [restart]
  have h₁ : s ≤ s + τ := le_self_add
  by_cases hp : p.1 ∈ S₀
  · rw [redraw_on har (hx p).1 hp, redraw_on har (hx p).1 hp,
      min_eq_right (har.trans (hrs.trans h₁)), min_eq_right (hrs.trans h₁),
      max_eq_left (hrs.trans h₁), min_eq_right (har.trans hrs), min_eq_right hrs,
      max_eq_left hrs]
    have m₁ := (hx p).2 hrs
    have m₂ := (hx p).2 h₁
    omega
  · rw [redraw_off (hx p).1 hp, redraw_off (hx p).1 hp]

lemma redraw_away (h0 : ∀ p, x p 0 = 0) (y : ClockField) (p : Tag) (hp : p.1 ∉ S₀) (τ : Time) :
    restart (fun _ => a) (redraw S₀ a r x y) p τ = restart (fun _ => a) x p τ := by
  simp only [restart]
  rw [redraw_off (h0 p) hp, redraw_off (h0 p) hp]

/-! ### The depth test -/

variable {S Λ₀ Λ : Finset ℤ} {K k : ℕ} {A : Tag → Set Time} {M : List SKey}

/-- Some site of S starts a chain of K launches in the word of the box. -/
def deepSet (S : Finset ℤ) (K : ℕ) (a r : Time) (Λ₀ : Finset ℤ) (A : Tag → Set Time) :
    Set ClockField :=
  {x | ∃ i ∈ S, deep K i (boxLetters a r Λ₀ (region A x))}

lemma deepSet_local (S : Finset ℤ) (K : ℕ) (a r : Time) (Λ₀ : Finset ℤ) (A : Tag → Set Time) :
    IsLocal A (deepSet S K a r Λ₀ A) :=
  words_local A a r Λ₀ a r Λ₀ fun W _ => ∃ i ∈ S, deep K i W

/-- The word of the box, read from the word of a larger box of the restarted
field. -/
lemma local_word (har : a ≤ r) (hA : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc a r ⊆ A p) (hΛ : Λ₀ ⊆ Λ)
    (hM : listed (restart (fun _ => a) z) Λ (r-a) M) :
    boxLetters a r Λ₀ (region A z) = (sletters M).filter fun w => decide (w.1 ∈ Λ₀) := by
  have h₁ := listed_filter (fun j => j ∈ Λ₀) hM
  have e : Λ.filter (fun j => j ∈ Λ₀) = Λ₀ := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hΛ h,h⟩⟩
  rw [e] at h₁
  have h₂ : listed (locField a r Λ₀ (region A z)) Λ₀ (r-a)
      (M.filter fun w => decide (w.1.1 ∈ Λ₀)) := by
    refine listed_congr (fun p hp τ hτ => ?_) h₁
    have hle : a + τ ≤ r := by
      rw [← add_tsub_cancel_of_le har]; gcongr
    have hr : a ≤ a + τ ∧ Ioc a (a+τ) ⊆ A p :=
      ⟨le_self_add,(Ioc_subset_Ioc_right hle).trans (hA p hp)⟩
    simp only [locField, hp, ite_true, min_eq_left hτ, region, hr, and_self, restart]
  rw [boxLetters_eq h₂]
  simp only [sletters, List.filter_map]
  rfl

/-- If the test passes, no site of S starts a chain of K launches in the word
of any larger box. -/
lemma shallow_of_test (har : a ≤ r) (hA : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc a r ⊆ A p) (hΛ : Λ₀ ⊆ Λ)
    (hΛ₀ : ∀ i ∈ S, Finset.Icc (i - 4*(K:ℤ)) (i + 4*K) ⊆ Λ₀)
    (hz : z ∉ deepSet S K a r Λ₀ A) (hM : listed (restart (fun _ => a) z) Λ (r-a) M) :
    ∀ i ∈ S, ¬ deep K i (sletters M) := by
  intro i hi hd
  refine hz ⟨i,hi,?_⟩
  rw [local_word har hA hΛ hM]
  refine deep_sublist (List.monotone_filter_right _ fun w hw => ?_) K i (deep_filter K i _ hd)
  rw [decide_eq_true_eq] at hw ⊢
  rw [abs_le] at hw
  exact hΛ₀ i hi (Finset.mem_Icc.2 ⟨by omega,by omega⟩)

/-- If the test passes, the heights on S rise by at most k over the strip,
above the first profile within 4k sites. -/
lemma height_of_test (har : a ≤ r) (hA : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc a r ⊆ A p) (hΛ : Λ₀ ⊆ Λ)
    (hΛ₀ : ∀ i ∈ S, Finset.Icc (i - 4*((k+1 : ℕ):ℤ)) (i + 4*((k+1 : ℕ):ℤ)) ⊆ Λ₀)
    (hz : z ∉ deepSet S (k+1) a r Λ₀ A) (hM : listed (restart (fun _ => a) z) Λ (r-a) M)
    {G : Profile ℝ} {m₁ : ℝ} (hG : ∀ i ∈ S, ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) → G j ≤ m₁) :
    ∀ i ∈ S, (sletters M).foldr readRow G i ≤ m₁ + k :=
  fun i hi => fold_shallow _ k i (shallow_of_test har hA hΛ hΛ₀ hz hM i hi) (hG i hi)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The chance that the depth test fails. -/
lemma deepSet_prob (h : MarkedClocks α P N B) (har : a ≤ r)
    (hA : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc a r ⊆ A p)
    (hΛ₀ : ∀ i ∈ S, Finset.Icc (i - 4*(K:ℤ)) (i + 4*K) ⊆ Λ₀) {T : ℝ} (hT : (r:ℝ) - a ≤ T)
    (hT₀ : 0 < T) (hK : 73*T ≤ K) :
    P {ω | fieldOf (N ω) (B ω) ∈ deepSet S K a r Λ₀ A} ≤
      S.card * ENNReal.ofReal (Real.exp (-T)) := by
  have sub : ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ deepSet S K a r Λ₀ A →
      ω ∈ ⋃ i ∈ S, {ω | chain (N ω) a K i (Ioc a r)} := by
    filter_upwards [regular_ae h.1] with ω hn
    rintro ⟨i,hi,hd⟩
    obtain ⟨L,hL,-⟩ := schedule_exists hn a r Λ₀
    rw [word_read hn (B ω) har hA hL] at hd
    exact mem_biUnion hi ((depth_word hn (B ω) hL (hΛ₀ i hi)).2 hd)
  have sub' : {ω | fieldOf (N ω) (B ω) ∈ deepSet S K a r Λ₀ A} ≤ᵐ[P]
      (⋃ i ∈ S, {ω | chain (N ω) a K i (Ioc a r)}) := sub
  refine (measure_mono_ae sub').trans ((measure_biUnion_finset_le _ _).trans ?_)
  have each : ∀ i ∈ S, P {ω | chain (N ω) a K i (Ioc a r)} ≤ ENNReal.ofReal (Real.exp (-T)) := by
    intro i _
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (depth_tail h har i hT hT₀ hK)
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end Competition

end TetrominoDeposition.Cell
