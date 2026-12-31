/- Le Chen. Charging the gaps once forces an encounter in every strip. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Bands

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.Variables (time_mono earlier before_after)
variable {M U : Set ℝ} {r C H d B : ℝ} {P : Layer → ℝ} {a b : Layer}
  {σ a₀ a₁ : Fin 4 → ℝ} {F : Finset (Fin 4)}

lemma telescope_all (hr : 0 < r) (hC : 0 ≤ C)
    (hg : GapBound M U P C) (hm : U ⊆ M)
    (hp : Portions r U F a₀ a₁) (ha : Mark M a) (hb : Mark M b) (hab : a ≤ b)
    (hl : ∀ t ∈ U, a ≤ before t) (hu : ∀ t ∈ U, after t ≤ b)
    (hc : ∀ t ∈ U, ∃ i ∈ F, t ∈ strips r i) :
    P a + ∑ i ∈ F, portionCost P a₀ a₁ i - 5*C ≤ P b := by
  let l := F.sort (· ≤ ·)
  have hf (i) : i ∈ l ↔ i ∈ F := Finset.mem_sort _
  have hs := telescope hr hg hm hp hb hu l (Finset.sortedLT_sort F).pairwise
    (fun i hi => (hf i).mp hi) ha hab
    (fun i hi => hl _ (hp.first i ((hf i).mp hi)).1)
    (fun t ht _ => by
      obtain ⟨i,hi,ht⟩ := hc t ht
      exact ⟨i,(hf i).mpr hi,ht⟩)
  have hn : l.Nodup := Finset.sort_nodup _ _
  have he : l.toFinset = F := by ext; simp [l]
  have hc' : l.length ≤ 4 := by simpa using hn.length_le_card
  have hc'' : (l.length : ℝ) ≤ 4 := by exact_mod_cast hc'
  rw [← he,List.sum_toFinset _ hn]
  linarith [mul_le_mul_of_nonneg_right hc'' hC]

theorem exhaust {m : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hd : 0 ≤ d) (hB : 0 < B)
    (hg : GapBound M U P (C*B)) (hm : U ⊆ M) (hU : U.Finite)
    (hin : ∀ t ∈ U, ∃ i, t ∈ strips r i)
    (ha : Mark M a) (hb : Mark M b) (hab : a ≤ b)
    (hl : ∀ t ∈ U, a ≤ before t) (hu : ∀ t ∈ U, after t ≤ b)
    (hlo : ∀ i, ∀ x ∈ U ∩ strips r i, ∀ y ∈ U ∩ strips r i, x ≤ y →
      (-d-σ i)*B ≤ P (after y) - P (before x))
    (h₁ : m - C*B ≤ P a) (h₂ : P b ≤ m - ((∑ i, σ i) - 1)*B + C*B)
    (hs : ∀ i, 10*H ≤ σ i) (hH : 1+7*C+4*d < H) :
    ∃ a₀ a₁, Portions r U Finset.univ a₀ a₁ ∧ ∀ i, portionCost P a₀ a₁ i ≤ (H-σ i)*B := by
  obtain ⟨F,a₀,a₁,hp,hc⟩ := portions r hU hin
  have hsum := telescope_all hr (mul_nonneg hC hB.le) hg hm hp ha hb hab hl hu hc
  let y := fun i => portionCost P a₀ a₁ i / B
  have hy (i) : y i * B = portionCost P a₀ a₁ i := div_mul_cancel₀ _ hB.ne'
  have htot : ∑ i ∈ F, y i ≤ 1 - (∑ i, σ i) + 7*C := by
    refine le_of_mul_le_mul_right ?_ hB
    rw [Finset.sum_mul,Finset.sum_congr rfl fun i _ => hy i]
    linarith
  have he : (∑ i, (if i ∈ F then y i + σ i else σ i)) = ∑ i ∈ F, y i + ∑ i, σ i := by
    simp_rw [show ∀ i, (if i ∈ F then y i + σ i else σ i) =
      (if i ∈ F then y i else 0)+σ i from fun i => by split <;> simp]
    rw [Finset.sum_add_distrib,← Finset.sum_filter]
    simp
  have hd' (i) (hi : i ∈ F) : -d ≤ y i + σ i := by
    have ht := hlo i _ (hp.first i hi) _ (hp.last i hi) (hp.bounds i hi _ (hp.last i hi)).1
    change _ ≤ portionCost P a₀ a₁ i at ht
    rw [← hy] at ht
    linarith [le_of_mul_le_mul_right ht hB]
  obtain ⟨rfl',he'⟩ := Match.all_used hd (show 0 ≤ 1+7*C by positivity) hH hs hd'
    (by rw [he]; linarith)
  refine ⟨a₀,a₁,rfl' ▸ hp,fun i => ?_⟩
  rw [← hy]
  exact mul_le_mul_of_nonneg_right (by linarith [he' i]) hB.le

end TetrominoDeposition.Sh.SquareMatch.Join
