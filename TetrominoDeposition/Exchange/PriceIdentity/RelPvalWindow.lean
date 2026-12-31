/-
Le Chen. RWbMeas models of pval on a fixed window and on windows with a moving
clock cut, valid on G without G being measurable.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RelRWbMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace RWbMeas

variable {X : Type*} [MeasurableSpace X] {G : Set X}

lemma pvalW_rel {N : X → Counts} {B : X → Bits} (hN : Measurable N) (hB : Measurable B)
    {s t : Time} (hst : s ≤ t) (x y : ℤ) (hg : ∀ ω ∈ G, Graphical.good (N ω)) :
    Nonempty (RWbMeas G (fun ω => PriceSample.pval (N ω) (B ω) s t x y)) := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  let L : ℤ → Set X := fun q => PriceTable.levSet U N B s t x y q
  have hLm (q : ℤ) : MeasurableSet (L q) := PriceTable.levSet_meas hC hN hB x y q
  have hdisj : ∀ q₁ q₂ : ℤ, q₁ ≠ q₂ → ∀ ω : X, ω ∈ L q₁ → ω ∈ L q₂ → False := by
    intro q₁ q₂ hne ω h1 h2
    obtain ⟨K₁, hK₁⟩ := h1
    obtain ⟨K₂, hK₂⟩ := h2
    have e1 := hK₁ (max K₁ K₂) (le_max_left _ _)
    have e2 := hK₂ (max K₁ K₂) (le_max_right _ _)
    have eq12 : (q₁ : ℝ) = (q₂ : ℝ) := e1.symm.trans e2
    exact hne (by exact_mod_cast eq12)
  have hiff (q : ℤ) (ω : X) (hωG : ω ∈ G) :
      (ω ∈ L q ↔ passage (N ω) (marks (B ω)) s t x y = (↑q : WithBot ℤ)) := by
    have hgd := hg ω hωG
    obtain ⟨hfin, -, -, hmax, -⟩ := (hU (N ω) hgd (Cell.marks (B ω))).2 s t hst y
    exact PriceTable.U_ev_iff_passage hgd hst hmax hfin
  have hbotiff (ω : X) (hωG : ω ∈ G) :
      (passage (N ω) (marks (B ω)) s t x y = ⊥ ↔ ω ∈ (⋃ q : ℤ, L q)ᶜ) := by
    constructor
    · intro hb hmem
      obtain ⟨q, hqL⟩ := Set.mem_iUnion.mp hmem
      have he := (hiff q ω hωG).mp hqL
      rw [hb] at he
      exact WithBot.coe_ne_bot he.symm
    · intro hS
      by_contra hnb
      obtain ⟨q₀, hq₀⟩ := WithBot.ne_bot_iff_exists.mp hnb
      have hmemL : ω ∈ L q₀ := (hiff q₀ ω hωG).mpr hq₀.symm
      exact hS (Set.mem_iUnion.mpr ⟨q₀, hmemL⟩)
  refine ⟨
    { botS := (⋃ q : ℤ, L q)ᶜ
      valR := fun ω => ∑' q : ℤ, if ω ∈ L q then (q : ℝ) else 0
      bot_meas := (MeasurableSet.iUnion hLm).compl
      val_meas := levTsum_meas hLm hdisj
      bot_iff := fun ω hωG => by
        rw [PriceTable.WbMeas.pval_bot_iff]
        exact hbotiff ω hωG
      val_eq := ?_ }⟩
  intro ω hωG
  rw [PriceTable.WbMeas.unbot_pval_eq]
  cases hp : passage (N ω) (marks (B ω)) s t x y with
  | bot =>
      have hno : ∀ q, ω ∉ L q := by
        intro q hqL
        have he := (hiff q ω hωG).mp hqL
        rw [hp] at he
        exact WithBot.coe_ne_bot he.symm
      have hval := levTsum_eq_zero ω hno
      rw [hval]
      simp
  | coe q₀ =>
      have hq₀L : ω ∈ L q₀ := (hiff q₀ ω hωG).mpr hp
      have hun : ∀ q, ω ∈ L q → q = q₀ := by
        intro q hqL
        by_contra hne
        exact hdisj q q₀ hne ω hqL hq₀L
      have hval := levTsum_eq_single ω hq₀L hun
      rw [hval]
      simp

lemma pvalW_all_rel {N : X → Counts} {B : X → Bits} (hN : Measurable N) (hB : Measurable B)
    (s t : Time) (x y : ℤ) (hg : ∀ ω ∈ G, Graphical.good (N ω)) :
    Nonempty (RWbMeas G (fun ω => PriceSample.pval (N ω) (B ω) s t x y)) := by
  by_cases hst : s ≤ t
  · exact pvalW_rel hN hB hst x y hg
  · have ht : t < s := lt_of_not_ge hst
    by_cases hxy : x = y
    · refine ⟨
        { botS := ∅
          valR := fun _ => 0
          bot_meas := MeasurableSet.empty
          val_meas := measurable_const
          bot_iff := ?_, val_eq := ?_ }⟩
      · intro ω hω
        rw [PriceTable.WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
      · intro ω hω
        rw [PriceTable.WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
    · refine ⟨
        { botS := Set.univ
          valR := fun _ => 0
          bot_meas := MeasurableSet.univ
          val_meas := measurable_const
          bot_iff := ?_, val_eq := ?_ }⟩
      · intro ω hω
        rw [PriceTable.WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
      · intro ω hω
        rw [PriceTable.WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]

def pvalRWindowJ_rel {N : X → Counts} {B : X → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : X → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (x y : ℤ) (hg : ∀ ω ∈ G, Graphical.good (N ω)) :
    RWbMeas G (fun ω => PriceSample.pval (N ω) (B ω) (Real.toNNReal (rfun ω)) hor x y) := by
  let Dom : ℕ → Set X := fun k =>
    match k with
    | 0 => {ω | rfun ω ≤ 0}
    | 1 => {ω | 0 < rfun ω ∧ rfun ω < horReal}
    | 2 => {ω | horReal ≤ rfun ω}
    | _ + 3 => ∅
  have hDom : ∀ k, MeasurableSet (Dom k) := by
    intro k
    match k with
    | 0 => exact measurableSet_le hrfun measurable_const
    | 1 => exact (measurableSet_lt measurable_const hrfun).inter (measurableSet_lt hrfun measurable_const)
    | 2 => exact measurableSet_le measurable_const hrfun
    | _ + 3 => exact MeasurableSet.empty
  apply RWbMeas.piecesW Dom hDom ?_ ?_
  · intro ω _
    by_cases h1 : rfun ω ≤ 0
    · exact ⟨0, h1⟩
    · by_cases h2 : rfun ω < horReal
      · exact ⟨1, lt_of_not_ge h1, h2⟩
      · exact ⟨2, le_of_not_gt h2⟩
  · intro k
    match k with
    | 0 =>
        apply RWbMeas.congr (RWbMeas.pvalW_all_rel (G := G ∩ Dom 0) hN hB 0 hor x y (fun ω hω => hg ω hω.1)).some
        intro ω hω
        rw [Real.toNNReal_of_nonpos hω.2]
    | 1 =>
        have hgrid (m : ℕ) : RWbMeas (G ∩ Dom 1)
            (fun ω => PriceSample.pval (N ω) (B ω) (gridTime m (rfun ω)) hor x y) := by
          have hci := RWbMeas.compInt
            (G := G ∩ Dom 1) (fun ω => ⌈rfun ω * (2:ℝ) ^ m⌉)
            ((ceil_mul_meas m).comp hrfun)
            (fun k : ℤ => (RWbMeas.pvalW_all_rel (G := G ∩ Dom 1) hN hB
              (Real.toNNReal ((k : ℝ) / (2:ℝ) ^ m)) hor x y (fun ω hω => hg ω hω.1)).some)
          apply RWbMeas.congr hci
          intro ω _
          rfl
        apply RWbMeas.limW hgrid
        intro ω hω
        have hr0 : 0 < rfun ω := hω.2.1
        have hrT : rfun ω < (hor : ℝ) := by rw [hhor]; exact hω.2.2
        have hp := passage_left_grid_ev (n := N ω) (b := B ω) (r := rfun ω) hor x y
          (hg ω hω.1) hr0 hrT
        filter_upwards [hp] with m hm
        rw [PriceTable.WbMeas.pval_eq_wbmap, PriceTable.WbMeas.pval_eq_wbmap, ← hm]
    | 2 =>
        have hbase : RWbMeas (G ∩ Dom 2)
            (fun _ : X => if x = y then (↑(0:ℝ) : WithBot ℝ) else ⊥) := by
          by_cases hxy : x = y
          · simp only [hxy, ite_true]
            exact RWbMeas.constW 0
          · simp only [hxy, ite_false]
            exact RWbMeas.botW
        apply RWbMeas.congr hbase
        intro ω hω
        have hdom2 : horReal ≤ rfun ω := hω.2
        have hr0 : 0 ≤ rfun ω := le_trans hhr0 hdom2
        have hcast : (hor : ℝ) ≤ (Real.toNNReal (rfun ω) : ℝ) := by
          rw [Real.coe_toNNReal _ hr0, hhor]
          exact hdom2
        have hrle : hor ≤ Real.toNNReal (rfun ω) := by exact_mod_cast hcast
        rw [PriceTable.WbMeas.pval_eq_wbmap, passage_le hrle]
        by_cases hxy : x = y <;> simp [hxy]
    | n + 3 =>
        apply RWbMeas.congr (RWbMeas.pvalW_all_rel (G := G ∩ Dom (n + 3)) hN hB 0 hor x y (fun ω hω => hg ω hω.1)).some
        intro ω hω
        have hh := hω.2
        simp [Dom] at hh

def pvalLWindowJ_rel {N : X → Counts} {B : X → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : X → ℝ} (hrfun : Measurable rfun)
    (x y : ℤ) (hg : ∀ ω ∈ G, Graphical.good (N ω)) :
    RWbMeas G (fun ω => PriceSample.pval (N ω) (B ω) 0 (Real.toNNReal (rfun ω)) x y) := by
  let Dom : ℕ → Set X := fun k =>
    match k with
    | 0 => {ω | rfun ω ≤ 0}
    | n + 1 => {ω | 0 < rfun ω ∧ rfun ω < (n : ℝ) + 2}
  have hDom : ∀ k, MeasurableSet (Dom k) := by
    intro k
    match k with
    | 0 => exact measurableSet_le hrfun measurable_const
    | n + 1 => exact (measurableSet_lt measurable_const hrfun).inter (measurableSet_lt hrfun measurable_const)
  apply RWbMeas.piecesW Dom hDom ?_ ?_
  · intro ω _
    by_cases h1 : rfun ω ≤ 0
    · exact ⟨0, h1⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (rfun ω)
      refine ⟨n + 1, lt_of_not_ge h1, ?_⟩
      show rfun ω < (n : ℝ) + 2
      linarith
  · intro k
    match k with
    | 0 =>
        apply RWbMeas.congr (RWbMeas.pvalW_all_rel (G := G ∩ Dom 0) hN hB 0 0 x y (fun ω hω => hg ω hω.1)).some
        intro ω hω
        rw [Real.toNNReal_of_nonpos hω.2]
    | n + 1 =>
        have hgrid (m : ℕ) : RWbMeas (G ∩ Dom (n + 1))
            (fun ω => PriceSample.pval (N ω) (B ω) 0 (gridTime m (rfun ω)) x y) := by
          have hci := RWbMeas.compInt
            (G := G ∩ Dom (n + 1)) (fun ω => ⌈rfun ω * (2:ℝ) ^ m⌉)
            ((ceil_mul_meas m).comp hrfun)
            (fun k : ℤ => (RWbMeas.pvalW_all_rel (G := G ∩ Dom (n + 1)) hN hB 0
              (Real.toNNReal ((k : ℝ) / (2:ℝ) ^ m)) x y (fun ω hω => hg ω hω.1)).some)
          apply RWbMeas.congr hci
          intro ω _
          rfl
        apply RWbMeas.limW hgrid
        intro ω hω
        have hr0 : 0 ≤ rfun ω := le_of_lt hω.2.1
        let sB : Time := Real.toNNReal ((n : ℝ) + 2)
        have hsB : (sB : ℝ) = (n : ℝ) + 2 := Real.coe_toNNReal _ (by positivity)
        have hrS : rfun ω < (sB : ℝ) := by rw [hsB]; exact hω.2.2
        have hp := passage_right_grid_ev (n := N ω) (b := B ω) (r := rfun ω) (0 : Time) sB x y
          (hg ω hω.1) hr0 (bot_le : (0 : Time) ≤ Real.toNNReal (rfun ω)) hrS
        filter_upwards [hp] with m hm
        rw [PriceTable.WbMeas.pval_eq_wbmap, PriceTable.WbMeas.pval_eq_wbmap]
        exact congrArg (WithBot.map (fun w : ℤ => (w : ℝ))) hm

end RWbMeas

end TetrominoDeposition.Exchange.PriceIdentity
