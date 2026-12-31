/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorWindow
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω]

/-- The profile that forbids all inputs but x as M grows. -/
def hill (x : ℤ) (M : ℕ) : Profile ℝ := fun j => if j = x then 0 else -M

/-- The value of a pair, read from the flow. -/
def pairRead (ρ : ℝ) (w : Window) (n : Counts) (x y : ℤ) : ℝ :=
  stable (fun M : ℕ => max (run ρ n full w.val.1 (hill x M) w.val.2 y) (-1)) (-1)

lemma pairRead_eq (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) :
    pairRead ρ w n x y = pairValue ρ n w x y := by
  apply stable_eq
  let V := run ρ n full w.val.1 (fun _ => 0) w.val.2 y
  have hV {x' v cs} (h : moves ρ n full w.val.1 y (Ioc w.val.1 w.val.2) cs x' v) : v ≤ V :=
    (run_max hn (fun _ => (0:ℝ))).2 ⟨x',v,cs,h,(zero_add v).symm⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (V+1)] with M hM
  have hr := run_max (ρ:=ρ) (b:=full) (s:=w.val.1) (t:=w.val.2) (y:=y) hn (hill x M)
  by_cases hb : best ρ n full w.val.1 w.val.2 x y = ⊥
  · obtain ⟨x',v,cs,h,e⟩ := hr.1
    have hx : x' ≠ x := by
      rintro rfl
      have := best_bot.mp hb
      exact (this ▸ (⟨cs,h⟩ : v ∈ valuesAt ρ n full w.val.1 w.val.2 x' y) : v ∈ (∅ : Set ℝ))
    have hle := hV h
    rw [e,hill,ite_eq_right hx,max_eq_right (by linarith),pairValue,hb,WithBot.unbotD_bot]
  · have h0 := (pair_path (w:=w) hρ).mp hb
    have hm := (best_coe hn w.property).mp ((pair_coe hρ).mpr ⟨h0,rfl⟩)
    obtain ⟨cs,hcs⟩ := hm.1
    have hg : IsGreatest {a | ∃ x' v cs, moves ρ n full w.val.1 y (Ioc w.val.1 w.val.2) cs x' v ∧
        a = hill x M x' + v} (pairValue ρ n w x y) := by
      refine ⟨⟨x,_,cs,hcs,by simp [hill]⟩,?_⟩
      rintro _ ⟨x',v,ds,h,rfl⟩
      by_cases hx : x' = x
      · subst hx
        simpa [hill] using hm.2 ⟨ds,h⟩
      · have := hV h
        rw [hill,ite_eq_right hx]
        linarith
    rw [hr.unique hg,max_eq_left (by linarith)]

lemma pairRead_meas (ρ : ℝ) (w : Window) (x y : ℤ) :
    Measurable fun n => pairRead ρ w n x y := by
  refine stable_measurable (fun M => ?_) measurable_const
  obtain ⟨read,hr,he⟩ := causal ρ w.val.1 w.val.2 y
  simp only [run,he]
  exact (hr.comp (((measurable_stopped _).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const)).max measurable_const

/-- The counts stopped at a. -/
def cutCounts (a : Time) (n : Counts) : Counts := fun i t => n i (min t a)

/-- A window before the cut reads only the stopped counts. -/
lemma pairRead_cut {a : Time} (h : w.val.2 ≤ a) :
    pairRead ρ w (cutCounts a n) x y = pairRead ρ w n x y := by
  obtain ⟨read,-,he⟩ := causal ρ w.val.1 w.val.2 y
  have e : stopped (cutCounts a n) (marks full) w.val.2 = stopped n (marks full) w.val.2 := by
    refine Prod.ext (funext fun i => funext fun r => ?_) (funext fun p => ?_)
    · simp only [stopped,cutCounts,min_assoc,min_eq_left h]
    · simp only [stopped,cutCounts,min_eq_left h]
  simp only [pairRead,run,he,e]

/-! ### Scores from the values -/

/-- The best tilted value, read over growing boxes of offsets. -/
def topRead (f : ℤ → ℝ) (v : ℝ) : ℝ :=
  stable (fun K : ℕ => (Finset.Icc (-(K:ℤ)) K).sup' ⟨0,by simp⟩
    fun i => if 0 ≤ f i then f i + v * i else 0) 0

lemma topRead_eq {f : ℤ → ℝ} (h0 : 0 ≤ f 0) {D : ℕ} (hD : ∀ i, 0 ≤ f i → |i| ≤ (D:ℤ)) :
    topRead f v = peak f v := by
  have bdd : BddAbove {a | ∃ i : ℤ, 0 ≤ f i ∧ a = f i + v * i} := by
    refine (((finite_Icc (-(D:ℤ)) D).image fun i => f i + v * i).subset ?_).bddAbove
    rintro _ ⟨i,hi,rfl⟩
    exact mem_image_of_mem _ (abs_le.mp (hD i hi))
  have base : 0 ≤ peak f v := h0.trans (le_csSup bdd ⟨0,h0,by simp⟩)
  apply stable_eq
  filter_upwards [eventually_ge_atTop D] with K hK
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    split
    · next h => exact le_csSup bdd ⟨i,h,rfl⟩
    · exact base
  · refine csSup_le ⟨_,0,h0,rfl⟩ ?_
    rintro _ ⟨i,hi,rfl⟩
    have hm : i ∈ Finset.Icc (-(K:ℤ)) K := by
      have := abs_le.mp (hD i hi)
      rw [Finset.mem_Icc]
      omega
    simpa only [ite_eq_left hi] using Finset.le_sup'
      (fun i : ℤ => if 0 ≤ f i then f i + v * i else 0) hm

lemma topRead_meas {F : Ω → ℤ → ℝ} (hF : ∀ i, Measurable fun ω => F ω i) (v : ℝ) :
    Measurable fun ω => topRead (F ω) v := by
  refine stable_measurable (fun K => ?_) measurable_const
  have h := Finset.measurable_sup' (s := Finset.Icc (-(K:ℤ)) K) ⟨0,by simp⟩
    (f := fun (i : ℤ) ω => if 0 ≤ F ω i then F ω i + v * i else 0) fun i _ =>
      Measurable.ite (measurableSet_le measurable_const (hF i))
        ((hF i).add_const _) measurable_const
  convert h using 1
  funext ω
  exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) ⟨0,by simp⟩
    (fun (i : ℤ) ω => if 0 ≤ F ω i then F ω i + v * i else 0) ω).symm

/-- All values and scores at one site from the values of the pairs. -/
def fieldOf (g : ℤ → ℤ → ℝ) (z : ℤ) : (ℤ → ℝ) × (EndFixed → ℝ → ℝ) :=
  (fun i => g (z+i) z,
    fun side u => topRead (fun i => g (side.start z i) (side.finish z i)) (slope side u))

lemma fieldOf_meas {G : Ω → ℤ → ℤ → ℝ} (h : ∀ x y, Measurable fun ω => G ω x y) (z : ℤ) :
    Measurable fun ω => fieldOf (G ω) z :=
  (Measurable.of_eval fun _ => h _ _).prodMk
    (Measurable.of_eval fun _ => Measurable.of_eval fun _ => topRead_meas (fun _ => h _ _) _)

lemma fan_zero (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) : 0 ≤ fan ρ n w z side 0 := by
  have h := best_self (ρ:=ρ) (b:=full) (y:=z) hρ hn w.property
  have : best ρ n full w.val.1 w.val.2 (side.start z 0) (side.finish z 0) ≠ ⊥ := by
    cases side <;> simp only [EndFixed.start,EndFixed.finish,add_zero] <;>
      exact ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℝ)).trans_le h)
  exact (pair_path hρ).mp this

lemma field_eq (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (z : ℤ) (w : Window) :
    fieldOf (pairValue ρ n w) z = anchorField ρ n z w := by
  refine Prod.ext rfl (funext fun side => funext fun u => ?_)
  change topRead (fan ρ n w z side) (slope side u) = score ρ n full z w side u
  rw [score_top hρ]
  exact topRead_eq (fan_zero hρ hn) fun i hi => ((score_attained (u:=0) hρ hn he).2 i hi).2.1

/-- The field, read from the counts. -/
def readField (ρ : ℝ) (n : Counts) : AnchorField := fun z w => fieldOf (pairRead ρ w n) z

lemma readField_meas (ρ : ℝ) : Measurable (readField ρ) :=
  Measurable.of_eval fun z => Measurable.of_eval fun w =>
    fieldOf_meas (fun x y => pairRead_meas ρ w x y) z

lemma readField_eq (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    readField ρ n = anchorField ρ n := by
  funext z w
  rw [← field_eq hρ hn he,readField]
  congr 1
  funext x y
  exact pairRead_eq hρ hn

lemma readField_cut {a : Time} (h : w.val.2 ≤ a) :
    readField ρ (cutCounts a n) z w = readField ρ n z w := by
  unfold readField
  congr 1
  funext x y
  exact pairRead_cut h

lemma readField_elapsed (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (a : Time) :
    readField ρ (elapsed a n) z w = anchorField ρ n z (moveWindow a w) := by
  rw [← field_eq hρ hn he,readField]
  congr 1
  funext x y
  rw [pairRead_eq hρ (elapsed_good hn a),pair_elapsed hn]

/-! ### The joint reader -/

def codeWindow (k : ℕ) (m : ℕ × ℕ) : Window :=
  ⟨((m.1 : Time)/(k+1),((max m.1 m.2 : ℕ) : Time)/(k+1)),by
    show (m.1 : Time)/(k+1) ≤ ((max m.1 m.2 : ℕ) : Time)/(k+1)
    gcongr
    exact le_max_left _ _⟩

lemma code_tick (k : ℕ) (w : Window) :
    codeWindow k (⌈w.val.1 * (k+1)⌉₊,⌈w.val.2 * (k+1)⌉₊) = tickWindow k w := by
  have h : ⌈w.val.1 * ((k:Time)+1)⌉₊ ≤ ⌈w.val.2 * ((k:Time)+1)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_left w.property _)
  simp only [codeWindow,tickWindow,tick,max_eq_right h]

def jointRead (ρ : ℝ) (p : Window × Counts) (z : ℤ) : (ℤ → ℝ) × (EndFixed → ℝ → ℝ) :=
  fieldOf (fun x y => stable (fun k => pairRead ρ (tickWindow k p.1) p.2 x y) (-1)) z

lemma jointRead_meas (ρ : ℝ) : Measurable (jointRead ρ) := by
  refine Measurable.of_eval fun z => fieldOf_meas (fun x y => ?_) z
  refine stable_measurable (fun k => ?_) measurable_const
  have h : Measurable fun q : (ℕ × ℕ) × Counts => pairRead ρ (codeWindow k q.1) q.2 x y :=
    measurable_from_prod_countable_right fun m => pairRead_meas ρ (codeWindow k m) x y
  have c : Measurable fun p : Window × Counts =>
      ((⌈p.1.val.1 * ((k:Time)+1)⌉₊,⌈p.1.val.2 * ((k:Time)+1)⌉₊),p.2) := by
    have h₁ : Measurable fun p : Window × Counts => p.1.val :=
      measurable_subtypeVal.comp measurable_fst
    exact ((Nat.measurable_ceil.comp (h₁.fst.mul_const _)).prodMk
      (Nat.measurable_ceil.comp (h₁.snd.mul_const _))).prodMk measurable_snd
  simpa only [comp_def,code_tick] using h.comp c

theorem anchorReader.{v} : AnchorReader.{v} := by
  refine ⟨fun ρ hρ => ⟨jointRead ρ,jointRead_meas ρ,fun n hn he w z => ?_⟩,
    fun S _ P _ N h => search_event h⟩
  have hρ := unit_mem hρ
  rw [← field_eq hρ hn he,jointRead]
  congr 1
  funext x y
  apply stable_eq
  filter_upwards [pair_right (ρ:=ρ) hn he w x y] with k hk
  rw [pairRead_eq hρ hn,hk]

end TetrominoDeposition.Sh.Anchor
