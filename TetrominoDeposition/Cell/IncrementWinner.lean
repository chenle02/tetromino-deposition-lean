/-
Le Chen. The bound at the winner, read on the line: the gain D is paid by contacts at a
bounded allowance and by rough bonds at dyadic levels. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementGain

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementSupply

variable {n : Counts} {s t : Time} {Z : Board} {h h' : Profile ℝ} {k : ℤ}

/-! ### The optimum on the line -/

lemma evaluates_congr {v : ℝ} (hZ : ∀ j, Z j ≠ ⊥ → h j = h' j) (g : evaluates Z h v) :
    evaluates Z h' v := by
  have : (fun i => Z i + (h i : Value)) = fun i => Z i + (h' i : Value) := by
    funext i
    by_cases hi : Z i = ⊥
    · simp [hi]
    · rw [hZ i hi]
  unfold evaluates at g ⊢
  rwa [this] at g

lemma joint_boards (n : Counts) (b : Marks) (t s : Time) (y a : ℤ) :
    joint n b t s y a = fun j => max (lineBoard n b s t 0 0 j) (lineBoard n b s t y a j) := by
  funext j
  simp [joint, lineBoard, left, right]

lemma joint_value (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) (h : Profile ℝ) :
    evaluates (joint n b t s y a) h
      (max (0 + flow realStep n b s h t 0) (a + flow realStep n b s h t y)) := by
  rw [joint_boards]
  exact evaluate_max (lineBoard_value hn hst b 0 0 h) (lineBoard_value hn hst b y a h)

lemma rest_flow (hn : good n) (b : Marks) (s : Time) :
    flow realStep n b 0 flat s = rest n b s := by
  funext j
  have := affine_height hn b s j 0
  rw [flat_eq, zero_mul, sub_zero] at this
  exact this

/-- M^a is the optimum of Ψ + φ at every age (Chapter 15). -/
lemma joint_best (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) :
    evaluates (joint n b t s y a) (rest n b s) (best n b t y a) := by
  have g := joint_value hn hst b y a (rest n b s)
  rw [← rest_flow hn, ← flow_comp reads_real hn b flat (show (0:Time) ≤ s from bot_le) hst,
    rest_flow hn, rest_flow hn, zero_add] at g
  exact g

/-! ### Contacts and rough bonds for a general board -/

/-- Both boundary totals are within c of the optimum. -/
def Near (Z : Board) (k : ℤ) (h : Profile ℝ) (c : ℝ) : Prop :=
  ((worth Z h - c : ℝ) : Value) ≤ Z k + (h k : Value) ∧
    ((worth Z h - c : ℝ) : Value) ≤ Z (k+1) + (h (k+1) : Value)

/-- The largest of the four bonds at i and k. -/
def bondAt (k : ℤ) (h : Profile ℝ) (i : ℤ) : ℝ :=
  max (max |h i - h (i-1)| |h (i+1) - h i|) (max |h (k+1) - h k| |h (k+2) - h (k+1)|)

/-- A contact at 8z with a bond above z − 1 at some optimal site. -/
def Rough (Z : Board) (k : ℤ) (h : Profile ℝ) (z : ℝ) : Prop :=
  Near Z k h (8*z) ∧ ∃ i, Z i + (h i : Value) = (worth Z h : Value) ∧ z < 1 + bondAt k h i

lemma Near.mono {c c' : ℝ} (g : Near Z k h c) (hc : c ≤ c') : Near Z k h c' :=
  ⟨(WithBot.coe_le_coe.mpr (by linarith)).trans g.1,
    (WithBot.coe_le_coe.mpr (by linarith)).trans g.2⟩

/-- The gain is at most 6Y, with a contact at 4Y; split Y at dyadic levels. -/
theorem boundary_paid (hE : ∀ h' : Profile ℝ, ∃ v, evaluates Z h' v) :
    boundary Z k h ≤ 6 * {_u : Unit | Near Z k h 4}.indicator 1 () +
      ∑' m : ℕ, 12 * 2^m * {_u : Unit | Rough Z k h (2^m)}.indicator 1 () := by
  obtain ⟨M, hM⟩ := hE h
  have hw : worth Z h = M := worth_eq hM
  obtain ⟨i, hi⟩ := hM.1
  change Z i + (h i : Value) = M at hi
  set Y := 1 + bondAt k h i
  have hb0 : 0 ≤ bondAt k h i := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hY : 1 ≤ Y := by simp only [Y]; linarith
  have win := fun i₀ (hp : 0 < holeTerm Z k i₀ true h) =>
    hole_winner Z k i₀ i true h M hE hi.ge (evaluates_le hM) hp
  have hD : ∀ i₀, holeTerm Z k i₀ true h ≤ 3*Y := fun i₀ => by
    by_cases hp : 0 < holeTerm Z k i₀ true h
    · exact (win i₀ hp).1
    · linarith
  by_cases h0 : boundary Z k h = 0
  · rw [h0]; exact bot_le
  have hN : Near Z k h (4*Y) := by
    by_contra hc
    refine h0 ?_
    have hz : ∀ i₀, holeTerm Z k i₀ true h = 0 := fun i₀ =>
      le_antisymm (not_lt.mp fun hp => hc (by
        rw [Near, hw]; exact (win i₀ hp).2)) (holeTerm_nonneg _ _ _ _ _)
    simp [boundary, hz]
  have hB : boundary Z k h ≤ ENNReal.ofReal (6*Y) := by
    refine (add_le_add (ENNReal.ofReal_le_ofReal (hD k)) (ENNReal.ofReal_le_ofReal
      (hD (k+1)))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  by_cases h1 : Y ≤ 1
  · refine le_trans ?_ le_self_add
    have hm : () ∈ {_u : Unit | Near Z k h 4} := hN.mono (by linarith)
    rw [indicator_of_mem hm, Pi.one_apply, mul_one]
    refine hB.trans ((ENNReal.ofReal_le_ofReal (show 6*Y ≤ 6 by linarith)).trans_eq ?_)
    exact ENNReal.ofReal_ofNat 6
  · obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (2:ℝ)^m < Y ∧ Y ≤ 2^(m+1) := by
      have hex : ∃ N : ℕ, Y ≤ 2^N := (pow_unbounded_of_one_lt Y one_lt_two).imp fun _ => le_of_lt
      classical
      have hs := Nat.find_spec hex
      have hpos : Nat.find hex ≠ 0 := fun e => h1 (by rw [e] at hs; simpa using hs)
      refine ⟨Nat.find hex - 1, not_le.mp (Nat.find_min hex (by omega)), ?_⟩
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]
    refine le_trans ?_ (le_add_self.trans' (le_tsum _ m))
    have hm : () ∈ {_u : Unit | Rough Z k h (2^m)} :=
      ⟨hN.mono (by rw [pow_succ] at hm2; linarith), i, by rw [hw]; exact hi, hm1⟩
    rw [indicator_of_mem hm, Pi.one_apply, mul_one]
    refine hB.trans ((ENNReal.ofReal_le_ofReal
      (show 6*Y ≤ 12 * 2^m by rw [pow_succ] at hm2; linarith)).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    simp

/-! ### On the line these are the events of the target -/

lemma near_contact (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) (c : ℝ) :
    Near (joint n b t s y a) (cut n b t s y a) (rest n b s) c ↔ Contact n b t s y a c := by
  rw [Near, worth_eq (joint_best hn hst b y a)]
  rfl

lemma rough_contact (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) (z : ℝ) :
    Rough (joint n b t s y a) (cut n b t s y a) (rest n b s) z ↔
      Contact n b t s y a (8*z) ∧ ∃ i : ℤ, total n b t s y a i = ((best n b t y a : ℝ) : Value) ∧
        z < 1 + bonds n b t s y a i := by
  rw [Rough, near_contact hn hst, worth_eq (joint_best hn hst b y a)]
  rfl

/-! ### The events read finitely many rewards -/

/-- A property of a board, a cut and a reward that reads the reward only
next to the support and the cut. -/
def Local (Φ : Board → ℤ → Profile ℝ → Prop) : Prop :=
  ∀ Z k h h', (∀ j, Z j ≠ ⊥ → h (j-1) = h' (j-1) ∧ h j = h' j ∧ h (j+1) = h' (j+1)) →
    h k = h' k → h (k+1) = h' (k+1) → h (k+2) = h' (k+2) → (Φ Z k h ↔ Φ Z k h')

lemma near_local (c : ℝ) : Local fun Z k h => Near Z k h c := by
  intro Z k h h' hs h0 h1 _
  have hw : worth Z h = worth Z h' := worth_congr fun j hj => (hs j hj).2.1
  simp only [Near, hw, h0, h1]

lemma rough_local (z : ℝ) : Local fun Z k h => Rough Z k h z := by
  intro Z k h h' hs h0 h1 h2
  have hw : worth Z h = worth Z h' := worth_congr fun j hj => (hs j hj).2.1
  refine and_congr (near_local _ Z k h h' hs h0 h1 h2) (exists_congr fun i => ?_)
  by_cases hi : Z i = ⊥
  · simp [hi]
  · obtain ⟨a, b, c⟩ := hs i hi
    simp only [bondAt, hw, a, b, c, h0, h1, h2]

lemma Local.eventually {Φ : Board → ℤ → Profile ℝ → Prop} (hΦ : Local Φ) {ι : Type*}
    {l : Filter ι} (hZ : {j | Z j ≠ ⊥}.Finite) (k : ℤ) {f : ι → Profile ℝ}
    (hf : ∀ j, ∀ᶠ q in l, f q j = h j) : ∀ᶠ q in l, (Φ Z k (f q) ↔ Φ Z k h) := by
  filter_upwards [(hZ.eventually_all).mpr fun j _ => (hf (j-1)).and ((hf j).and (hf (j+1))),
    hf k, hf (k+1), hf (k+2)] with q h1 h2 h3 h4
  exact hΦ Z k _ _ h1 h2 h3 h4

end Competition

end TetrominoDeposition.Cell
