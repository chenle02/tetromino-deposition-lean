/-
Le Chen. Mark-indexed arrival jump jUp (E: launchArr, S: stayUp), pure algebra,
bridge values below a ring of either mark, and below-cut arrays and labels.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LabelTie
public import TetrominoDeposition.Exchange.PriceIdentity.LaunchArrJump
public import TetrominoDeposition.Exchange.PriceIdentity.PassBefore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma stayUp_at (a : ℤ) (F : ℤ → WithBot ℝ) : stayUp a F a = F a + 1 := by
  simp [stayUp]

lemma stayUp_ne {a y : ℤ} (hy : y ≠ a) (F : ℤ → WithBot ℝ) : stayUp a F y = F y := by
  simp [stayUp, hy]

lemma stayUp_max (a : ℤ) (F G : ℤ → WithBot ℝ) (y : ℤ) :
    stayUp a (fun z => max (F z) (G z)) y = max (stayUp a F y) (stayUp a G y) := by
  by_cases hy : y = a
  · subst hy
    simp only [stayUp]
    exact wb_max_add _ _ _
  · simp [stayUp, hy]

lemma stayUp_add_right (a : ℤ) (F : ℤ → WithBot ℝ) (c : WithBot ℝ) (y : ℤ) :
    stayUp a (fun z => F z + c) y = stayUp a F y + c := by
  by_cases hy : y = a
  · subst hy
    simp only [stayUp]
    ac_rfl
  · simp [stayUp, hy]

lemma stayUp_support_subset (a : ℤ) (F : ℤ → WithBot ℝ) :
    {z : ℤ | stayUp a F z ≠ ⊥} ⊆ insert a {z : ℤ | F z ≠ ⊥} := by
  intro z hz
  by_cases hza : z = a
  · exact Set.mem_insert_iff.mpr (Or.inl hza)
  · apply Set.mem_insert_iff.mpr
    right
    change stayUp a F z ≠ ⊥ at hz
    rw [stayUp_ne hza F] at hz
    exact hz

lemma stayUp_support_finite {F : ℤ → WithBot ℝ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (a : ℤ) :
    {z : ℤ | stayUp a F z ≠ ⊥}.Finite :=
  (hF.insert a).subset (stayUp_support_subset a F)

/-- Mark-indexed arrival update at a launch: E uses `launchArr`, S uses `stayUp`. -/
def jUp (m : Bool) (a : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if m then PriceSample.launchArr a F y else stayUp a F y

lemma jUp_true (a : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) :
    jUp true a F y = PriceSample.launchArr a F y := rfl

lemma jUp_false (a : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) :
    jUp false a F y = stayUp a F y := rfl

lemma jUp_max (m : Bool) (a : ℤ) (F G : ℤ → WithBot ℝ) (y : ℤ) :
    jUp m a (fun z => max (F z) (G z)) y = max (jUp m a F y) (jUp m a G y) := by
  cases m with
  | true => exact launchArr_max a F G y
  | false => exact stayUp_max a F G y

lemma jUp_add_right (m : Bool) (a : ℤ) (F : ℤ → WithBot ℝ) (c : WithBot ℝ) (y : ℤ) :
    jUp m a (fun z => F z + c) y = jUp m a F y + c := by
  cases m with
  | true => exact launchArr_add_right a F c y
  | false => exact stayUp_add_right a F c y

lemma jUp_far (m : Bool) {a y : ℤ} (h1 : y ≠ a) (h2 : y ≠ a - 1) (h3 : y ≠ a + 1)
    (F : ℤ → WithBot ℝ) : jUp m a F y = F y := by
  cases m with
  | true => exact launchArr_far h1 h2 h3 F
  | false => exact stayUp_ne h1 F

lemma jUp_support_finite {F : ℤ → WithBot ℝ}
    (hF : {z : ℤ | F z ≠ ⊥}.Finite) (m : Bool) (a : ℤ) :
    {z : ℤ | jUp m a F z ≠ ⊥}.Finite := by
  cases m with
  | true => exact launchArr_support_finite hF a
  | false => exact stayUp_support_finite hF a

lemma bridgeAt_eq_of_mark {n : Counts} {b : Bits} {u : Time} {a : ℤ} {m : Bool}
    (hmark : b (a, leftLim (n a) u) = m) (w : ℤ) :
    bridgeAt n b u a w =
      if m then (if w = a then ((1 : ℝ) : WithBot ℝ)
        else if w = a - 1 ∨ w = a + 1 then ((0 : ℝ) : WithBot ℝ) else ⊥)
      else (if w = a then ((1 : ℝ) : WithBot ℝ) else ⊥) := by
  cases m with
  | true => rw [bridgeAt_E_of_mark hmark]; simp
  | false => rw [bridgeAt_S_of_mark hmark]; simp

lemma wb_max_bridge_E (X : ℤ → WithBot ℝ) (a y : ℤ) :
    max (X y) ((if y = a then ((1 : ℝ) : WithBot ℝ)
      else if y = a - 1 ∨ y = a + 1 then ((0 : ℝ) : WithBot ℝ) else ⊥) + X a) =
      PriceSample.launchArr a X y := by
  by_cases hy0 : y = a
  · subst y
    simp [PriceSample.launchArr, add_comm]
    rw [add_comm]
    exact le_one_add_self _
  · by_cases hyne : y = a - 1 ∨ y = a + 1
    · simp [PriceSample.launchArr, hy0, hyne]
    · simp [PriceSample.launchArr, hy0, hyne]

lemma wb_max_bridge_S (X : ℤ → WithBot ℝ) (a y : ℤ) :
    max (X y) ((if y = a then ((1 : ℝ) : WithBot ℝ) else ⊥) + X a) =
      stayUp a X y := by
  by_cases hy0 : y = a
  · subst y
    simp [stayUp, add_comm]
    rw [add_comm]
    exact le_one_add_self _
  · simp [stayUp, hy0]

lemma bridgeAt_max_eq_jUp {n : Counts} {b : Bits} {u : Time} {a : ℤ} {m : Bool}
    (hmark : b (a, leftLim (n a) u) = m) (X : ℤ → WithBot ℝ) (y : ℤ) :
    max (X y) (bridgeAt n b u a y + X a) = jUp m a X y := by
  rw [bridgeAt_eq_of_mark hmark y]
  cases m with
  | true => simpa [jUp] using wb_max_bridge_E X a y
  | false => simpa [jUp] using wb_max_bridge_S X a y

/-- Below-ring A arrivals as a functional of `(n, b, u, a, hor, l)`. -/
def dAb (n : Counts) (b : Bits) (u : Time) (a : ℤ) (hor : Time)
    (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  max (PriceSample.dA n b u hor l y) (bridgeAt n b u a y + PriceSample.dA n b u hor l a)

def dJb (n : Counts) (b : Bits) (u : Time) (a : ℤ) (hor : Time)
    (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  max (PriceSample.dJ n b u hor l y) (bridgeAt n b u a y + PriceSample.dJ n b u hor l a)

def fAb (n : Counts) (b : Bits) (u : Time) (a : ℤ) (hor : Time)
    (l : Ordered.Offers) (bp : ℝ) (y : ℤ) : WithBot ℝ :=
  max (dAb n b u a hor l y) (dJb n b u a hor l y + (bp : WithBot ℝ))

def labAb (n : Counts) (b : Bits) (u : Time) (a : ℤ) (hor : Time)
    (l : Ordered.Offers) (bp : ℝ) (y : ℤ) : Option Bool :=
  labVal (dAb n b u a hor l y) (dJb n b u a hor l y) bp

lemma labAt_eq_labVal (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers)
    (bp : ℝ) (y : ℤ) :
    PriceSample.labAt n b r hor l bp y =
      labVal (PriceSample.dA n b r hor l y) (PriceSample.dJ n b r hor l y) bp := rfl

lemma dAb_eq_jUp {n : Counts} {b : Bits} {u : Time} {a : ℤ} {m : Bool} {hor : Time}
    {l : Ordered.Offers} (hmark : b (a, leftLim (n a) u) = m) (y : ℤ) :
    dAb n b u a hor l y = jUp m a (PriceSample.dA n b u hor l) y :=
  bridgeAt_max_eq_jUp hmark _ y

lemma dJb_eq_jUp {n : Counts} {b : Bits} {u : Time} {a : ℤ} {m : Bool} {hor : Time}
    {l : Ordered.Offers} (hmark : b (a, leftLim (n a) u) = m) (y : ℤ) :
    dJb n b u a hor l y = jUp m a (PriceSample.dJ n b u hor l) y :=
  bridgeAt_max_eq_jUp hmark _ y

lemma fAb_eq_jUp_fArr {n : Counts} {b : Bits} {u : Time} {a : ℤ} {m : Bool} {hor : Time}
    {l : Ordered.Offers} (hmark : b (a, leftLim (n a) u) = m) (bp : ℝ) (y : ℤ) :
    fAb n b u a hor l bp y = jUp m a (PriceSample.fArr n b u hor l bp) y := by
  unfold fAb
  rw [dAb_eq_jUp hmark y, dJb_eq_jUp hmark y]
  have hF : PriceSample.fArr n b u hor l bp =
      (fun z => max (PriceSample.dA n b u hor l z)
        (PriceSample.dJ n b u hor l z + (bp : WithBot ℝ))) := rfl
  rw [hF, jUp_max, jUp_add_right]

lemma labVal_stayUp_pair (dA dJ : ℤ → WithBot ℝ) (a : ℤ) (bp : ℝ) (y : ℤ) :
    labVal (stayUp a dA y) (stayUp a dJ y) bp = labVal (dA y) (dJ y) bp := by
  by_cases hy : y = a
  · subst hy
    rw [stayUp_at, stayUp_at]
    exact labVal_add_one_pair _ _ _
  · rw [stayUp_ne hy, stayUp_ne hy]

lemma labAb_eq_labAt_of_false {n : Counts} {b : Bits} {u : Time} {a : ℤ} {hor : Time}
    {l : Ordered.Offers} (hmark : b (a, leftLim (n a) u) = false) (bp : ℝ) (y : ℤ) :
    labAb n b u a hor l bp y = PriceSample.labAt n b u hor l bp y := by
  unfold labAb
  rw [dAb_eq_jUp hmark y, dJb_eq_jUp hmark y, jUp_false, jUp_false,
    labVal_stayUp_pair, ← labAt_eq_labVal]

lemma exists_dA_dJ_below_jUp {n : Counts} {b : Bits} (hn : good n) (hex : exactDepth n)
    {hor u : Time} (hu0 : (0 : Time) < u) (huh : u ≤ hor)
    {a : ℤ} {m : Bool} (hra : ring n a u) (hmark : b (a, leftLim (n a) u) = m)
    (l : Ordered.Offers) (Yfin : Finset ℤ) (hYne : Yfin.Nonempty) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ y ∈ Yfin,
      (PriceSample.dA n b s hor l y = jUp m a (PriceSample.dA n b u hor l) y) ∧
      (PriceSample.dJ n b s hor l y = jUp m a (PriceSample.dJ n b u hor l) y) := by
  obtain ⟨s_lo, hsu, hbody⟩ := exists_dA_dJ_jump_below hn hex hu0 huh hra l Yfin hYne
  refine ⟨s_lo, hsu, fun s hs y hy => ?_⟩
  obtain ⟨hA, hJ⟩ := hbody s hs y hy
  constructor
  · rw [hA]; exact bridgeAt_max_eq_jUp hmark _ y
  · rw [hJ]; exact bridgeAt_max_eq_jUp hmark _ y

end TetrominoDeposition.Exchange.PriceIdentity
