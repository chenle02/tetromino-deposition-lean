/-
Le Chen. Replacing the clocks of a box by an independent copy. Book, Chapter 15 (the redraw in
L:fixed-redraw).
-/
module

public import TetrominoDeposition.Cell.CutIndependence
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace BoxRedraw

/-- The sites of S on the times (a, s]. -/
def strip (S : Set ℤ) (a s : Time) : Tag → Set Time :=
  fun p => {v | p.1 ∈ S ∧ v ∈ Ioc a s}

/-- Everything else. -/
def outside (S : Set ℤ) (a s : Time) : Tag → Set Time :=
  fun p => (strip S a s p)ᶜ

lemma strip_disjoint (S : Set ℤ) (a s : Time) (p : Tag) :
    Disjoint (outside S a s p) (strip S a s p) :=
  disjoint_compl_left

open scoped Classical in
/-- A field from the counts outside the box and the counts inside it. -/
def join (S : Set ℤ) (a s : Time) (z : (Observation → ℕ) × (Observation → ℕ)) : ClockField :=
  fun p t => if p.1 ∈ S then
      z.1 (p,0,min t a) + z.2 (p,a,max a (min t s)) + z.1 (p,s,max t s)
    else z.1 (p,0,t)

lemma join_meas (S : Set ℤ) (a s : Time) : Measurable (join S a s) := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun t => ?_
  unfold join
  split
  · fun_prop
  · fun_prop

/-- The field x with its clocks in the box replaced by those of y. -/
def redraw (S : Set ℤ) (a s : Time) (x y : ClockField) : ClockField :=
  join S a s (region (outside S a s) x,region (strip S a s) y)

lemma redraw_meas (S : Set ℤ) (a s : Time) :
    Measurable fun z : ClockField × ClockField => redraw S a s z.1 z.2 :=
  (join_meas S a s).comp (((region_meas _).comp measurable_fst).prodMk
    ((region_meas _).comp measurable_snd))

lemma region_strip {S : Set ℤ} {a s : Time} {p : Tag} (hp : p.1 ∈ S) {u v : Time}
    (x : ClockField) (hau : a ≤ u) (huv : u ≤ v) (hvs : v ≤ s) :
    region (strip S a s) x (p,u,v) = x p v - x p u := by
  have : u ≤ v ∧ Ioc u v ⊆ strip S a s p :=
    ⟨huv,fun w hw => ⟨hp,lt_of_le_of_lt hau hw.1,hw.2.trans hvs⟩⟩
  simp only [region, this, and_self, ite_true]

lemma region_before {S : Set ℤ} {a s : Time} {p : Tag} {v : Time} (hv : v ≤ a) (x : ClockField) :
    region (outside S a s) x (p,0,v) = x p v - x p 0 := by
  have : (0:Time) ≤ v ∧ Ioc 0 v ⊆ outside S a s p :=
    ⟨bot_le,fun w hw hw' => absurd (hw.2.trans hv) (not_le.2 hw'.2.1)⟩
  simp only [region, this, and_self, ite_true]

lemma region_after {S : Set ℤ} {a s : Time} {p : Tag} {v : Time} (hv : s ≤ v) (x : ClockField) :
    region (outside S a s) x (p,s,v) = x p v - x p s := by
  have : s ≤ v ∧ Ioc s v ⊆ outside S a s p :=
    ⟨hv,fun w hw hw' => absurd hw'.2.2 (not_le.2 hw.1)⟩
  simp only [region, this, and_self, ite_true]

lemma region_off {S : Set ℤ} {a s : Time} {p : Tag} (hp : p.1 ∉ S) (v : Time) (x : ClockField) :
    region (outside S a s) x (p,0,v) = x p v - x p 0 := by
  have : (0:Time) ≤ v ∧ Ioc 0 v ⊆ outside S a s p := ⟨bot_le,fun w _ hw' => hp hw'.1⟩
  simp only [region, this, and_self, ite_true]

/-- A field with good paths is recovered from its two parts. -/
lemma join_self {S : Set ℤ} {a s : Time} (has : a ≤ s) {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) :
    join S a s (region (outside S a s) x,region (strip S a s) x) = x := by
  funext p t
  obtain ⟨h0,hm⟩ := hx p
  unfold join
  split
  · rename_i hp
    dsimp only
    rw [region_before (min_le_right t a), region_after (le_max_right t s),
      region_strip hp x le_rfl (le_max_left _ _) (max_le has (min_le_right t s)), h0, Nat.sub_zero]
    rcases le_total t a with h|h
    · rw [min_eq_left h, max_eq_right (h.trans has), min_eq_left (h.trans has), max_eq_left h]
      simp
    · rcases le_total t s with h'|h'
      · rw [min_eq_right h, max_eq_right h', min_eq_left h', max_eq_right h]
        have := hm h
        omega
      · rw [min_eq_right h, max_eq_left h', min_eq_right h', max_eq_right has]
        have := hm has
        have := hm h'
        omega
  · rename_i hp
    dsimp only
    rw [region_off hp, h0, Nat.sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The two parts of the field are independent. -/
lemma parts_law (h : MarkedClocks α P N B) (S : Set ℤ) (a s : Time) :
    P.map (fun ω => (region (outside S a s) (clocksOf N B ω),region (strip S a s) (clocksOf N B ω))) =
      (P.map (region (outside S a s) ∘ clocksOf N B)).prod
        (P.map (region (strip S a s) ∘ clocksOf N B)) :=
  (indepFun_iff_map_prod_eq_prod_map_map
    ((region_meas _).comp (clocks_meas h)).aemeasurable
    ((region_meas _).comp (clocks_meas h)).aemeasurable).1
    (region_pair h _ _ (strip_disjoint S a s))

/-- The redrawn field has the law of the field. -/
theorem redraw_law (h : MarkedClocks α P N B) (S : Set ℤ) {a s : Time} (has : a ≤ s) :
    (P.prod P).map (fun w => redraw S a s (clocksOf N B w.1) (clocksOf N B w.2)) =
      P.map (clocksOf N B) := by
  have m := clocks_meas h
  have mo : Measurable (region (outside S a s) ∘ clocksOf N B) := (region_meas _).comp m
  have ms : Measurable (region (strip S a s) ∘ clocksOf N B) := (region_meas _).comp m
  have e₁ : (fun w : Ω × Ω => redraw S a s (clocksOf N B w.1) (clocksOf N B w.2)) =
      join S a s ∘ Prod.map (region (outside S a s) ∘ clocksOf N B)
        (region (strip S a s) ∘ clocksOf N B) := rfl
  rw [e₁, ← Measure.map_map (join_meas S a s) (mo.prodMap ms),
    ← Measure.map_prod_map _ _ mo ms, ← parts_law h S a s,
    Measure.map_map (join_meas S a s) (show Measurable fun ω =>
      (region (outside S a s) (clocksOf N B ω),region (strip S a s) (clocksOf N B ω)) from
        mo.prodMk ms)]
  refine Measure.map_congr ?_
  filter_upwards [field_paths h] with ω hω
  exact join_self has hω

/-- The old content of the box is independent of the redrawn field. -/
theorem redraw_indep (h : MarkedClocks α P N B) (S : Set ℤ) (a s : Time) :
    IndepFun (fun w : Ω × Ω => region (strip S a s) (clocksOf N B w.1))
      (fun w => redraw S a s (clocksOf N B w.1) (clocksOf N B w.2)) (P.prod P) := by
  have m := clocks_meas h
  have mo : Measurable (region (outside S a s) ∘ clocksOf N B) := (region_meas _).comp m
  have ms : Measurable (region (strip S a s) ∘ clocksOf N B) := (region_meas _).comp m
  obtain ⟨T,hT⟩ : ∃ T, T = region (strip S a s) ∘ clocksOf N B := ⟨_,rfl⟩
  obtain ⟨E,hE⟩ : ∃ E, E = region (outside S a s) ∘ clocksOf N B := ⟨_,rfl⟩
  rw [← hT] at ms
  rw [← hE] at mo
  have hi : IndepFun (fun w : Ω × Ω => T w.1) (Prod.map E T) (P.prod P) := by
    have mp : Measurable (Prod.map E T) := mo.prodMap ms
    refine (indepFun_iff_map_prod_eq_prod_map_map (ms.comp measurable_fst).aemeasurable
      mp.aemeasurable).2 ?_
    have e₁ : (fun w : Ω × Ω => (T w.1,Prod.map E T w)) =
        MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω => (T ω,E ω)) T := rfl
    have e₂ : P.map (fun ω => (T ω,E ω)) = (P.map T).prod (P.map E) := by
      rw [hT, hE]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        ((region_meas _).comp m).aemeasurable ((region_meas _).comp m).aemeasurable).1
        (region_pair h _ _ fun p => (strip_disjoint S a s p).symm)
    have e₃ : (P.prod P).map (fun w : Ω × Ω => T w.1) = P.map T := by
      rw [show (fun w : Ω × Ω => T w.1) = T ∘ Prod.fst from rfl,
        ← Measure.map_map ms measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    change (P.prod P).map (fun w : Ω × Ω => (T w.1,Prod.map E T w)) =
      ((P.prod P).map (fun w : Ω × Ω => T w.1)).prod ((P.prod P).map (Prod.map E T))
    rw [e₁, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ms.prodMk mo).prodMap ms),
      ← Measure.map_prod_map _ _ (ms.prodMk mo) ms, e₂, Measure.prodAssoc_prod, e₃,
      ← Measure.map_prod_map _ _ mo ms]
  rw [hT, hE] at hi
  exact hi.comp measurable_id (join_meas S a s)

/-- The redrawn field outside the sites of S. -/
lemma redraw_off {S : Set ℤ} {a s : Time} {x : ClockField} {p : Tag} (h0 : x p 0 = 0)
    (hp : p.1 ∉ S) (y : ClockField) (t : Time) : redraw S a s x y p t = x p t := by
  simp only [redraw, join, hp, ite_false]
  rw [region_off hp, h0, Nat.sub_zero]

/-- The redrawn field at a site of S. -/
lemma redraw_on {S : Set ℤ} {a s : Time} (has : a ≤ s) {x : ClockField} {p : Tag}
    (h0 : x p 0 = 0) (hp : p.1 ∈ S) (y : ClockField) (t : Time) :
    redraw S a s x y p t = x p (min t a) + (y p (max a (min t s)) - y p a) +
      (x p (max t s) - x p s) := by
  simp only [redraw, join, hp, ite_true]
  rw [region_before (min_le_right t a), region_after (le_max_right t s),
    region_strip hp y le_rfl (le_max_left _ _) (max_le has (min_le_right t s)), h0, Nat.sub_zero]

/-- The redraw does not change the increments after s. -/
lemma redraw_restart {S : Set ℤ} {a s : Time} (has : a ≤ s) {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (y : ClockField) :
    restart (fun _ => s) (redraw S a s x y) = restart (fun _ => s) x := by
  funext p t
  obtain ⟨h0,hm⟩ := hx p
  simp only [restart]
  by_cases hp : p.1 ∈ S
  · rw [redraw_on has h0 hp, redraw_on has h0 hp, min_eq_right (has.trans le_self_add),
      min_eq_right has, min_eq_right (le_self_add : s ≤ s + t), min_eq_left le_rfl,
      max_eq_left (le_self_add : s ≤ s + t), max_eq_left le_rfl]
    have := hm (le_self_add : s ≤ s + t)
    omega
  · rw [redraw_off h0 hp, redraw_off h0 hp]

end BoxRedraw

end TetrominoDeposition.Cell
