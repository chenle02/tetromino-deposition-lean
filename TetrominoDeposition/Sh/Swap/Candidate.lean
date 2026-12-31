/- Le Chen. J1–J3. Pay the conditional loss at the guard using only half the matching probability. -/
module

public import TetrominoDeposition.Sh.Swap.Almost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

def trust (t : Trial) (κ : Measure R) (c : Changes R) (p : ℝ) (b j : ℕ) :=
  Radii.trusted κ (c j) (t.strips b j) (p/2)

lemma candidate (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hp : 0 < p)
    (hd : t.covers j) (hj : j ∈ t.indices)
    (hr : t.RegularInput κ c x) (hs : x ∈ t.shells j)
    (ht : t.lenses x ∈ t.trust κ c p b j)
    {H : Set R} (hH : ENNReal.ofReal p ≤ κ H)
    (h : ∀ a ∈ H, let y := t.change c j x a
      t.diagonal j x y ∧ ∀ᵐ f ∂t.M.fresh, (t.patch j).fill x f ∈ t.shells j →
        let u := (t.patch j).fill y f
        ∀ k l, t.Works j (t.assigned j u k l) ∧
          Arrays (t.B.windows j) (t.original x l) (t.assigned j u k l)) :
    x ∈ t.attempt κ c p b j := by
  have hguard : x ∈ t.guard b j := by rw [guard_eq]; exact ht.1
  refine ⟨⟨hs,hguard⟩,?_⟩
  let missed := {a | values (c j (t.lenses x) a) ∉ t.strips b j}
  let S := {a | (x,a) ∈ t.passes c b j}
  have hle : κ H ≤ κ (S ∪ missed) := by
    apply measure_mono_ae
    filter_upwards [hr.changes j hj] with a ha hm
    by_cases hv : values (c j (t.lenses x) a) ∈ t.strips b j
    · have hy : t.change c j x a ∈ t.guard b j := by
        rw [guard_eq]
        rw [← ha.1.2] at hv
        exact hv
      have hsafe := safe_of_match hg hU op hd hs (near_change hc hj ha.1)
        (hr.typical.fill j) (ha.2.fill j) (h a hm).2
      exact Or.inl ⟨hsafe,hy,(h a hm).1⟩
    exact Or.inr hv
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := p/2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  exact hH.trans (hle.trans ((measure_union_le _ _).trans (add_le_add le_rfl ht.2)))

def many (t : Trial) (E : ℕ → Set Pairs) : Set Pairs :=
  {x | t.indices.card < 100 * (t.indices.filter fun j => x ∈ E j).card}

def unavailable (t : Trial) (κ : Measure R) (c : Changes R) (extra : ℕ → Set (Clock × Clock))
    (p : ℝ) (b j : ℕ) := (t.lenses ⁻¹' (extra j ∩ t.trust κ c p b j))ᶜ

def losses (t : Trial) (κ : Measure R) (c : Changes R) (extra : ℕ → Set (Clock × Clock))
    (p : ℝ) (b : ℕ) :=
  t.many (fun j => (t.shells j)ᶜ) ∪ t.many (t.unavailable κ c extra p b)

lemma count_attempts {extra : ℕ → Set (Clock × Clock)}
    (h : x ∉ t.losses κ c extra p b) {bad : Finset ℕ} (hbad : 25 * bad.card ≤ t.indices.card)
    (ha : ∀ j ∈ t.indices, j ∉ bad → x ∈ t.shells j → t.lenses x ∈ extra j →
      t.lenses x ∈ t.trust κ c p b j → x ∈ t.attempt κ c p b j) :
    9 * t.indices.card ≤ 10 * (t.indices.filter fun j => x ∈ t.attempt κ c p b j).card := by
  let missed := fun E : ℕ → Set Pairs => t.indices.filter fun j => x ∈ E j
  have hit (E : ℕ → Set Pairs) (j : ℕ) (hj : j ∈ t.indices) (h : x ∈ E j) :
      j ∈ missed E := Finset.mem_filter.mpr ⟨hj,h⟩
  let L := missed (fun j => (t.shells j)ᶜ)
  let D := t.indices.filter fun j => x ∈ t.unavailable κ c extra p b j
  let A := t.indices.filter fun j => x ∈ t.attempt κ c p b j
  have hL : 100 * L.card ≤ t.indices.card := not_lt.mp fun e => h (.inl e)
  have hD : 100 * D.card ≤ t.indices.card := not_lt.mp fun e => h (.inr e)
  have hs : t.indices ⊆ bad ∪ L ∪ D ∪ A := by
    intro j hj
    by_cases hb : j ∈ bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
    by_cases hl : x ∈ t.shells j
    · by_cases hd : t.lenses x ∈ extra j ∩ t.trust κ c p b j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,ha j hj hb hl hd.1 hd.2⟩)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hd⟩))
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hit (fun i => (t.shells i)ᶜ) j hj hl)))
  have h₀ := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_le (bad ∪ L) D
  have h₂ := Finset.card_union_le bad L
  change _ ≤ 10 * A.card
  omega

end Trial

end TetrominoDeposition.Sh.Swap
