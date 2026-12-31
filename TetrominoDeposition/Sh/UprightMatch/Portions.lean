/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchPortions.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Faces
public import TetrominoDeposition.Sh.UprightMatch.Constants

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {Q N : Set (ℝ × Tag)}

/-- The portion of p in one strip, between its first and last added launch. The upper bound
hc on its cost is the one that `uses_all` gives. It nearly fills the strip and follows one
line i, at nearly full cost, and it is near the ends of the line at both faces. -/
theorem strip_use (hY : Cutting Y) (hp : p.Valid Y o) {S : Scales}
    {v a r d e s H D δ : ℝ} {k : ℕ} {l : Fin k → Datum} (hl : Single S v a r d e s H l N Y)
    (hA : Allowed D δ d l) (hr : 0 < r) (hd : 0 < d) (hB : 0 ≤ S.B r) (hH : 0 ≤ H+D+e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) {t₀ t₁ : ℝ} (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N)
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hu : Used Q p t₀)
    (ha : a ≤ t₀) (hb : t₁ ≤ a+d*r) (hz : t₁ < 0 ∨ 0 < t₀)
    (hc : (cost v (p.restrict (before t₀) (after t₁))) ≤ (H-s)*S.B r) :
    t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧ ∃ i,
      (-s+(l i).2.2-e)*S.B r ≤ (cost v (p.restrict (before t₀) (after t₁))) ∧
      |(p.site (before t₀):ℝ)/S.W r - (l i).1| ≤ (1+D)*e ∧
      |(p.site (after t₁):ℝ)/S.W r - (l i).2.1| ≤ (1+D)*e := by
  obtain ⟨-,h⟩ := strip_portion hY hp hl hA hB hH hQ hN h0 h1 h01 hu ha hb hz
  obtain ⟨g0,g1,i,hn,hi⟩ := h hc
  obtain ⟨f0,f1⟩ := face_sites hY hp h0 h1 h01 hr hd (hA.1 i).2.2.1 hn ha g0 hb g1
  exact ⟨g0,g1,i,hi,f0,f1⟩

/-- Both joins cost at most (1+2c+4d+2L) B, from the total cost and crude lower bounds of
the other parts. -/
theorem joins_upper (hY : Cutting Y) (hp : p.Valid Y o) {t₀ t₁ : Fin 4 → ℝ}
    (h01 : ∀ i, t₀ i ≤ t₁ i) (hlt : ∀ i j, i < j → t₁ i < t₀ j)
    (h0 : ∀ i, p.On o (before (t₀ i))) (h1 : ∀ i, p.On o (after (t₁ i)))
    {g m κ c d L v B : ℝ} {σ : Fin 4 → ℝ} (hV : (cost v p) - g ≤ m - (∑ i, σ i - 1)*B)
    (hu : m - κ - c*B ≤ (cost v (p.restrict p.first (before (t₀ 0)))) - g)
    (hw : κ - c*B ≤ (cost v (p.restrict (after (t₁ 3)) p.last)))
    (hs : ∀ i, (-d - σ i)*B ≤ (cost v (p.restrict (before (t₀ i)) (after (t₁ i)))))
    (j₁ : -(L*B) ≤ (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))))
    (hm : -(L*B) ≤ (cost v (p.restrict (after (t₁ 1)) (before (t₀ 2)))))
    (j₂ : -(L*B) ≤ (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3))))) :
    (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))) ≤ (1+2*c+4*d+2*L)*B ∧
      (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3)))) ≤ (1+2*c+4*d+2*L)*B := by
  have hf := four_parts hY hp h01 hlt h0 h1 v
  rw [Fin.sum_univ_four] at hV
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have s3 := hs 3
  constructor <;> linarith

/-- The strips on both sides of a short join follow lines of one index, if the join costs at
most A B. Here the ends of the lines at the common face are separated by δ. -/
theorem join_index {X : AxisZ} (hY : Cutting Y) (hp : p.Valid Y o)
    {c d v ρ W B K A L δ' η f δ : ℝ} (h1 : p.On o (after c)) (h0 : p.On o (before d))
    (hcd : c < d) (hs : SeesSame Y X p (after c) (before d))
    (hT : Swaps.BoundedPaths X o v ρ W B 8 K A L δ' η) (n₁ : |c| ≤ 8*ρ) (n₂ : |d| ≤ 8*ρ)
    (hK : |(p.site (after c):ℝ)| ≤ K*W) (hδ : d - c ≤ δ'*ρ) (hW : 0 < W)
    (hA : (cost v (p.restrict (after c) (before d))) ≤ A*B)
    {k : ℕ} {l l' : Fin k → Datum} {i j : Fin k} (hl : ∀ i j, i < j → (l i).2.1 + δ ≤ (l j).2.1)
    (he : ∀ i, (l' i).1 = (l i).2.1) (f1 : |(p.site (after c):ℝ)/W - (l i).2.1| ≤ f)
    (f2 : |(p.site (before d):ℝ)/W - (l' j).1| ≤ f) (hf : 2*f + η < δ) : i = j :=
  same_line hW hl he f1 f2 ((short_join hY hp h1 h0 hcd hs hT n₁ n₂ hK hδ).2 hA) hf

end TetrominoDeposition.Sh.Upright.MatchPort
