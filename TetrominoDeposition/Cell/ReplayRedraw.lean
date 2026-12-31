/-
Le Chen. Redraw proof: the replay bound for the redrawn field, from the depth tests of both
fields and the range of the old heights below the box. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ReplayDepth

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

variable {n : Counts} {B : Bits} {a r s t : Time}

lemma field_path (hn : regular n) (B : Bits) (p : Tag) :
    fieldOf n B p 0 = 0 ∧ Monotone (fieldOf n B p) := by
  have hs := (decomposition _ hn B |>.2 p.2).1 p.1
  exact ⟨hs.1,hs.2.1⟩

lemma box_large (Λ₀ : Finset ℤ) : ∀ᶠ q : ℕ in atTop, Λ₀ ⊆ Finset.Ico (-q : ℤ) (q+2) := by
  have h : ∀ᶠ q : ℕ in atTop, ∀ j ∈ Λ₀, j ∈ Finset.Ico (-q : ℤ) (q+2) :=
    (Filter.eventually_all_finset Λ₀).2 fun j _ => by
      filter_upwards [eventually_ge_atTop j.natAbs] with q hq
      rw [Finset.mem_Ico]
      omega
  exact h.mono fun q hq j hj => hq j hj

open IncrementSupply in
/-- The replay bound for the redraw of the box S × (a,r]. If both fields pass
the depth test with k+1 launches, and the old heights at time a lie between
m₀ on S and m₁ within 4k sites of S, a counted contact of the old field at h
is one of the redrawn field at h + 2 (m₁ + k - m₀). -/
theorem replay_redraw (hn : good n) (S Λ₀ Λ₁ : Finset ℤ) (k : ℕ) (A : Tag → Set Time)
    (har : a ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (Y α i : ℤ) (h : ℝ)
    (hA : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc a r ⊆ A p)
    (hΛ₀ : ∀ i ∈ S, Finset.Icc (i - 4*((k+1 : ℕ):ℤ)) (i + 4*((k+1 : ℕ):ℤ)) ⊆ Λ₀)
    (hΛ₁ : ∀ i ∈ S, ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) → j ∈ Λ₁) (y : ClockField)
    (hN : ∀ᶠ q : ℕ in atTop, nice (redraw (S : Set ℤ) a r (fieldOf n B) y) a r s t q)
    (dx : fieldOf n B ∉ deepSet S (k+1) a r Λ₀ A)
    (dx' : redraw (S : Set ℤ) a r (fieldOf n B) y ∉ deepSet S (k+1) a r Λ₀ A) {m₀ m₁ : ℝ}
    (lo : ∀ j ∈ S, m₀ ≤ rest n (marks B) a j) (up : ∀ j ∈ Λ₁, rest n (marks B) a j ≤ m₁)
    (hx : fieldOf n B ∈ countedField t s Y α i h) :
    redraw (S : Set ℤ) a r (fieldOf n B) y ∈
      countedField t s Y α i (h + 2 * max (m₁ + k - m₀) 0) := by
  have px := field_path hn.1 B
  have ea : ∀ᶠ q : ℕ in atTop, ∀ j ∈ Λ₁, ∃ V,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a V ∧
        ((sletters V).foldr readRow flat) j = rest n (marks B) a j :=
    (Filter.eventually_all_finset Λ₁).2 fun j _ => field_rest hn B a j
  have er : ∀ᶠ q : ℕ in atTop, ∀ j ∈ S, ∃ V,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) r V ∧
        ((sletters V).foldr readRow flat) j = rest n (marks B) r j :=
    (Filter.eventually_all_finset S).2 fun j _ => field_rest hn B r j
  -- the first profile within 4k sites of S, on the word of a large box
  have first : ∀ q : ℕ, (∀ j ∈ Λ₁, ∃ V, listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a V ∧
      ((sletters V).foldr readRow flat) j = rest n (marks B) a j) → ∀ K : List SKey,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a K →
      ∀ i ∈ S, ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) → (sletters K).foldr readRow flat j ≤ m₁ := by
    intro q ha K hK i hi j hj
    obtain ⟨V,hV,e⟩ := ha j (hΛ₁ i hi j hj)
    rw [hK.unique hV, e]
    exact up j (hΛ₁ i hi j hj)
  have hm : ∀ j ∈ S, rest n (marks B) r j ≤ m₁ + k := by
    obtain ⟨q,hb,ha,hr⟩ := ((box_large Λ₀).and (ea.and er)).exists
    intro j hj
    obtain ⟨Vr,M,K,hVr,hM,hK,eVr⟩ := field_splits hn.1 B har (Finset.Ico (-q : ℤ) (q+2))
    obtain ⟨V,hV,e⟩ := hr j hj
    have g := height_of_test har hA hb hΛ₀ dx hM (first q ha K hK) j hj
    rw [← e, ← hVr.unique hV, eVr, List.foldr_append]
    exact g
  have hm' : ∀ᶠ q : ℕ in atTop, ∀ M K : List SKey,
      listed (restart (fun _ => a) (redraw (S : Set ℤ) a r (fieldOf n B) y))
        (Finset.Ico (-q : ℤ) (q+2)) (r-a) M →
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a K →
      ∀ j ∈ S, (sletters M).foldr readRow ((sletters K).foldr readRow flat) j ≤ m₁ + k := by
    filter_upwards [box_large Λ₀, ea] with q hb ha M K hM hK
    exact height_of_test har hA hb hΛ₀ dx' hM (first q ha K hK)
  exact replay_counted hn S har hrs hst Y α i h (redraw_later har px y le_rfl)
    (redraw_later har px y hrs) (fun p τ hτ => redraw_before har (fun p => (px p).1) y p hτ)
    (fun p hp τ => redraw_away (fun p => (px p).1) y p hp τ) hN lo hm hm' hx

end Competition

end TetrominoDeposition.Cell
