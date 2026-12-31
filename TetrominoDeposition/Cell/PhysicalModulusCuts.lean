/-
Le Chen. B09 cut foundations: ordinary route splits, uniqueness of junction per cut, boundary
junction values, and measurability of the slab record map.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget
public import TetrominoDeposition.Cell.CutRoute
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.StripPathUnique
public import TetrominoDeposition.Cell.PhysicalScaleRatioShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace PhysicalModulus

/-- A route on an empty time window is a stay at its site with zero weight. -/
lemma route_empty_window {n : Counts} {b : Marks} {s : Time} {w : Set Time}
    {x y q : ℤ} {cs : List ℤ} (hw : w = ∅) (h : Route n b s y w cs x q) :
    cs = [] ∧ x = y ∧ q = 0 := by
  cases h with
  | stop => exact ⟨rfl, rfl, rfl⟩
  | step hu _ _ _ _ _ => simp_all

lemma modOrdCut_of_route {n : Counts} {b : Marks} {s r t : Time}
    {cs : List ℤ} {x y q : ℤ}
    (hsr : s ≤ r) (hrt : r ≤ t) (h : Route n b s y (Ioc s t) cs x q) :
    ∃ p : ℤ, modOrdCut n b s t cs x y q r p := by
  obtain ⟨z, l, es, dA, dB, hl, he, hcs, hq⟩ := cut_route hsr hrt h
  exact ⟨z, l, es, dB, dA, hl, he, hcs, hq⟩

/-- Two ordinary cuts at the same r of the same route word give the same junction site
and weights, via StripPath.agree on the shared later window Ioc r t. -/
lemma modOrdCut_unique_at {n : Counts} {bm : Bits} {s r t : Time}
    {cs : List ℤ} {x y q p₁ p₂ : ℤ}
    (h₁ : modOrdCut n (marks bm) s t cs x y q r p₁)
    (h₂ : modOrdCut n (marks bm) s t cs x y q r p₂) : p₁ = p₂ := by
  obtain ⟨l₁, es₁, dB₁, dA₁, hl₁, he₁, hcs₁, hq₁⟩ := h₁
  obtain ⟨l₂, es₂, dB₂, dA₂, hl₂, he₂, hcs₂, hq₂⟩ := h₂
  have hcat : l₁ ++ es₁ = l₂ ++ es₂ := by rw [← hcs₁, ← hcs₂]
  have ha := StripPath.agree hl₁ hl₂ hcat
  exact ha.1

lemma modOrdCut_at_right {n : Counts} {b : Marks} {s t : Time}
    {cs : List ℤ} {x y q p : ℤ}
    (hcut : modOrdCut n b s t cs x y q t p) : p = y := by
  obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := hcut
  have hne : (Ioc t t : Set Time) = ∅ := by simp
  exact (route_empty_window hne hl).2.1

lemma modOrdCut_at_left {n : Counts} {b : Marks} {s t : Time}
    {cs : List ℤ} {x y q p : ℤ}
    (hcut : modOrdCut n b s t cs x y q s p) : p = x := by
  obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := hcut
  have hne : (Ioc s s : Set Time) = ∅ := by simp
  obtain ⟨he_nil, hxp, _⟩ := route_empty_window hne he
  exact hxp.symm

/-- Slab record map is a measurable function of the (Counts, Marks) record pair. -/
lemma measurable_modSlab_pair (s e : Time) :
    Measurable (fun x : Counts × Marks => modSlab x.1 x.2 s e) :=
  PhysicalScaleRatio.measurable_resumeAt s |>.comp (Graphical.measurable_stopped e)

/-- Local interval constancy of cut splits on a finite route. For every cut r with
s < r there is r₀ with s ≤ r₀ < r and one fixed list split and junction site z that
give valid sub-routes on w ∩ Ioi r' and Ioc s r' for every r' in [r₀, r). -/
lemma cut_interval_const {n : Counts} {b : Marks} {s : Time} {w : Set Time}
    {cs : List ℤ} {x y q : ℤ} (h : Route n b s y w cs x q) (left : w ⊆ Ioi s)
    {r : Time} (hsr : s < r) (base : ∀ r' : Time, r' ∈ Ico s r → Ioc s r' ⊆ w) :
    ∃ (r₀ : Time) (z : ℤ) (l e : List ℤ) (dB dA : ℤ), s ≤ r₀ ∧ r₀ < r ∧
      ∀ r' : Time, r₀ ≤ r' → r' < r →
        Route n b r' y (w ∩ Ioi r') l z dB ∧
        Route n b s z (Ioc s r') e x dA ∧ cs = l ++ e ∧ q = dA + dB := by
  revert left r
  induction h with
  | stop no =>
    intro left r hsr base
    exact ⟨s, _, [], [], 0, 0, le_rfl, hsr,
      fun r' hr₀ hr'le =>
        ⟨.stop (fun v hv => no v hv.1),
         .stop (fun v hv => no v (base r' ⟨hr₀, hr'le⟩ hv)),
         by simp, by simp⟩⟩
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    intro left r hsr base
    have hsu : s < u := left hu
    by_cases hr : r ≤ u
    · have hbase_t : ∀ r' : Time, r' ∈ Ico s r → Ioc s r' ⊆ Ioo s u := by
        intro r' hr' v hv
        exact ⟨hv.1, lt_of_le_of_lt hv.2 (lt_of_lt_of_le hr'.2 hr)⟩
      obtain ⟨r₀, z, l, e, dB, dA, hr₀s, hr₀r, hIH⟩ :=
        ih (fun v hv => hv.1) hsr hbase_t
      refine ⟨r₀, z, c :: l, e, weight g (y - i) c + dB, dA, hr₀s, hr₀r, ?_⟩
      intro r' hr₀' hr'lt
      obtain ⟨hl, he, hcs, hq⟩ := hIH r' hr₀' hr'lt
      have hr'u : r' < u := lt_of_lt_of_le hr'lt hr
      have heq : Ioo s u ∩ Ioi r' = Ioo r' u := by
        ext v
        constructor
        · intro hv
          exact ⟨hv.2, hv.1.2⟩
        · intro hv
          have hsv : s < v := lt_of_le_of_lt (le_trans hr₀s hr₀') hv.1
          exact ⟨⟨hsv, hv.2⟩, hv.1⟩
      rw [heq] at hl
      exact ⟨.step ⟨hu, hr'u⟩ fire hit (fun v hv => last v hv.1) read hl,
        he, by simp [hcs], by rw [hq]; ring⟩
    · have hur : u < r := lt_of_not_ge hr
      refine ⟨u, y, [], c :: rest, 0, weight g (y - i) c + q, le_of_lt hsu, hur, ?_⟩
      intro r' hr₀' hr'lt
      have hsr'le : s ≤ r' := le_trans (le_of_lt hsu) hr₀'
      have hsub := base r' ⟨hsr'le, hr'lt⟩
      exact ⟨.stop (fun v hv hcv => (not_lt_of_ge (le_trans (last v hv.1 hcv) hr₀')) hv.2),
        .step ⟨hsu, hr₀'⟩ fire hit (fun v hv => last v (hsub hv)) read tail,
        by simp, by simp⟩

end PhysicalModulus

end TetrominoDeposition.Cell
