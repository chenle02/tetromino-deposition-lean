/- Le Chen. The exceptional radii and the common successful event. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Apply

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore
open Cell (fillAt Tag)

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {τ : Measure Cut}
  {j : ℕ} {x y : Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)} {a : A}

/-- R4 is applied to the two copies separately. -/
lemma count_bad (I : Finset ℕ) (F : Bool → ℕ → Prop)
    (h : ∀ k, ((I.filter fun j => ¬ F k j).card : ℝ) ≤ 1/50 * I.card) :
    25 * (I.filter fun j => ¬ (F true j ∧ F false j)).card ≤ I.card := by
  have hs : (I.filter fun j => ¬ (F true j ∧ F false j)) ⊆
      (I.filter fun j => ¬ F true j) ∪ I.filter fun j => ¬ F false j := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h1 := h true
  have h2 := h false
  have : (25 * (I.filter fun j => ¬ (F true j ∧ F false j)).card : ℝ) ≤ I.card := by
    have : ((I.filter fun j => ¬ (F true j ∧ F false j)).card : ℝ) ≤
      (I.filter fun j => ¬ F true j).card + (I.filter fun j => ¬ F false j).card := by
      exact_mod_cast hc
    linarith
  exact_mod_cast this

def GoodLevel (t : Swap.Trial) (F : Design) (x : Pairs) (k : Bool) (j : ℕ) :=
  Meets t.B F (specimen t k) (Swap.counts (side k x.2)) (side k x.1) j

lemma exceptions (hx : Both t F x) :
    ∃ bad ⊆ t.indices, 25 * bad.card ≤ t.indices.card ∧
      ∀ j ∈ t.indices, j ∉ bad → ∀ k, GoodLevel t F x k j := by
  let q := GoodLevel t F x
  refine ⟨t.indices.filter fun j => ¬(q true j ∧ q false j),
    Finset.filter_subset _ _,count_bad t.indices q (fun k => (hx k).2.2),?_⟩
  intro j hj hbad k
  have h : q true j ∧ q false j := by
    by_contra hh
    exact hbad (Finset.mem_filter.mpr ⟨hj,hh⟩)
  cases k
  · exact h.2
  · exact h.1

/-- A single measurable set works for every admitted filling, even after
excluding the samples on which a clock realization fails. -/
theorem successful (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hg : t.B.Geometry) (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ))
    (ht : AllTests t.B F v t.n) (hp : Packet t.B F t.M v t.n p C η κ c extra)
    (hx : Both t F x) (hy : Typical t F G v p κ c extra x) (hj : j ∈ t.indices)
    (hm : ∀ k, GoodLevel t F x k j) (hs : x ∈ t.shells j) (he : t.lenses x ∈ extra j) :
    ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧
      ∀ a ∈ H, Wins t j x (t.change c j x a) := by
  have h0 := admits op hρ hn ht hy.xgood.point.plain hj hs
  obtain ⟨_,h⟩ := hy.rewards j hj
  obtain ⟨H,hH,hprob,Hs⟩ := h he t.L ((t.n : ℝ)^(6 : ℝ)) (specimen t)
    (fun k => Swap.counts (side k x.2)) (fun k => side k x.1) (cap_pos _ _)
    ((hx true).1 j hj).1 (fun k =>
      ⟨by cases k <;> exact sees hy.xgood.point.direct _,((hx k).1 j hj).2,hm k⟩) h0
  obtain ⟨N,hN,mN,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hy.changed j hj))
  refine ⟨H \ N,hH.diff mN,by rwa [measure_sdiff_null hz],?_⟩
  rintro a ⟨ha,han⟩
  have hok : t.exactAt c j x a ∧ Stable t F G (t.change c j x a) :=
    not_not.mp fun hnot => han (hN hnot)
  refine wins op hg hρ hn ht hj hs hy.xgood hok.2 rfl
    (Swap.Trial.near_change hp.changes hj hok.1) ?_
  intro f hf k l m s hv hq hsee
  have heq : t.viewAt (t.change c j x a) = values (c j (t.lenses x) a) :=
    congrArg values hok.1.2
  rw [heq] at hsee
  obtain ⟨h₁,h₂,h₃,_⟩ := Hs a ha f hf k l m hv hq hsee
  exact ⟨⟨hv,hq,h₁,h₂⟩,h₃⟩

def OriginalAt (t : Swap.Trial) (F : Design) (v : ℝ) (j : ℕ) :=
  ∀ (X : AxisZ) (s : Vacancy.Trial), 0 < t.L → 5*t.L ≤ F.τ * t.B.S.B (radius j) →
    Passes F.E F.Φ t.B.S v (radius j) t.B.h ((t.n : ℝ)^(6 : ℝ)) X → Sees X s →
    Ready t.B.S (radius j) t.L F.τ ((t.n : ℝ)^(6 : ℝ)) s →
      (t.B.windows j).Fits s ∧ (t.B.windows j).Catches s t.L

lemma works (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ)) (ht : AllTests t.B F v t.n)
    (hx : Both t F x) (hy : Point t F G x) (hj : j ∈ t.indices)
    (ho : OriginalAt t F v j) (hs : x ∈ t.shells j) (k : Bool) :
    t.Works j (t.original x k) := by
  have h0 := admits op hρ hn ht hy.plain hj hs k k
  simp only [Match.assigned,ite_true] at h0
  have hv := hy.direct k
  obtain ⟨hl,hready⟩ := (hx k).1 j hj
  exact ⟨hv.1,hv.2,ho _ _ (cap_pos _ _) hl h0 (sees hy.direct k) hready⟩

end TetrominoDeposition.Sh.SquareMatch.Build
