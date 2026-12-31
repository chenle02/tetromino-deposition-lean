/-
Le Chen. The two exteriors of the path from what it does in strips 1 and 4. The line of
strip 1 starts at a witness at -2r, that of strip 4 ends at one at 2r. First the bounds with
the offsets, as `rebuild` takes them, then without them, as `joins_upper` does. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.MatchPairs
public import TetrominoDeposition.Exchange.MatchHole
public import TetrominoDeposition.Exchange.MatchLevels
public import TetrominoDeposition.Exchange.MatchOuterPieces

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ} {Y : AxisZ} {o : ZeroOption} {p : History} {a d e σ D t₀ t₁ : ℝ} {l : Datum}

/-- The offset of the witness i from its prefix up to -2r. -/
def leadAt (S : Scales) (v r κ : ℝ) (s : System) (q : Bool → History) (c : Bool → ℝ)
    (i : Bool) (x : ℝ) : ℝ :=
  lead (S.B r) κ (classCost s v i) (((q i).restrict (q i).first (before x)).cost v - c i)

lemma fore_lead (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (κ : ℝ)
    (i : Bool) {x : ℝ} (hx : |x| ≤ 8*r) :
    fore v (S.B r) κ (q i) x ≤ leadAt S v r κ s q c i x ∧
      leadAt S v r κ s q c i x ≤ fore v (S.B r) κ (q i) x + τ := by
  obtain ⟨r1,r2,-⟩ := h.orig.room
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  have hr := h.pos.1
  have o1 : (q i).On none (before x) := run_on (h.wit.runs i).1 (by linarith) (by linarith)
  refine ⟨?_,lead_fore hB h.wit h.orig.good κ i o1⟩
  rw [leadAt,lead,le_div_iff₀ hB]
  have := (fore_cost (v := v) hB h.wit h.orig.good κ i o1).1
  linarith

/-- hu of `rebuild`, with the offset of the line itself. -/
theorem first_follow (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (hW : 0 < S.W r) (κ : ℝ) {g : ℝ} {i J : Bool} (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest)) (ho : Offered s J p.start g)
    (f : Follow S v (-(2*r)) d e σ D r l p t₀ t₁)
    (hl : l.1 = (q i).site (before (-(2*r)))/S.W r) (hD : |l.1| ≤ D) (ha : -(2*r) ≤ t₀)
    (he : 0 ≤ e) (hδ : (1+D)*e ≤ δ) (hK : D+(1+D)*e ≤ K) (ht : p.On o (before t₀))
    (hs : SeesSame Y s.axis p p.first (before t₀)) :
    classCost s v J - κ + (leadAt S v r κ s q c i (-(2*r)) + (if i = J then 0 else ξ) -
        (η+τ)) * S.B r ≤ (p.restrict p.first (before t₀)).cost v - g := by
  have hr := h.pos.1
  have hD0 := (abs_nonneg _).trans hD
  have he' : e ≤ δ := by nlinarith
  obtain ⟨n1,n2⟩ := face_witness hW f.start hl hD
  have h1 := first_offset hB h κ (i := i) hY hp ho ht hs
    (abs_le.mpr ⟨by linarith [f.first,mul_le_mul_of_nonneg_right he' hr.le],
      by linarith [mul_nonneg (he.trans he') hr.le]⟩)
    (n2.trans (mul_le_mul_of_nonneg_right hK hW.le))
    (by rw [abs_sub_comm]; exact n1.trans (mul_le_mul_of_nonneg_right hδ hW.le))
  have h2 := (fore_lead hB h κ i (x := -(2*r)) (abs_le.mpr ⟨by linarith,by linarith⟩)).2
  refine le_trans ?_ h1
  have := mul_le_mul_of_nonneg_right h2 hB.le
  linarith

/-- hw of `rebuild`, with the offset of the line itself. -/
theorem last_follow (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (hW : 0 < S.W r) (κ : ℝ) {i : Bool} (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest))
    (f : Follow S v a d e σ D r l p t₀ t₁) (had : a+d*r = 2*r)
    (hl : l.2.1 = (q i).site (before (2*r))/S.W r) (hD : |l.2.1| ≤ D) (ha : t₁ ≤ 2*r)
    (he : 0 ≤ e) (hδ : (1+D)*e ≤ δ) (hK : D+(1+D)*e ≤ K) (ht : p.On o (after t₁))
    (hs : SeesSame Y s.axis p (after t₁) p.last) :
    κ + (aft v (S.B r) κ (q i) (2*r) - (η+τ)) * S.B r ≤
      (p.restrict (after t₁) p.last).cost v := by
  have hr := h.pos.1
  have hD0 := (abs_nonneg _).trans hD
  have he' : e ≤ δ := by nlinarith
  obtain ⟨n1,n2⟩ := face_witness hW f.stop hl hD
  have h3 := f.last
  rw [sub_mul] at h3
  exact last_offset hB h κ (i := i) hY hp ht hs
    (abs_le.mpr ⟨by linarith [mul_nonneg (he.trans he') hr.le],
      by linarith [mul_le_mul_of_nonneg_right he' hr.le]⟩)
    (n2.trans (mul_le_mul_of_nonneg_right hK hW.le))
    (by rw [abs_sub_comm]; exact n1.trans (mul_le_mul_of_nonneg_right hδ hW.le))

/-- An exterior bound without its offset p ≥ -M, as `joins_upper` takes it. -/
lemma crude_outer {m x p y ε M B : ℝ} (hB : 0 ≤ B) (h : m + (p+y-ε)*B ≤ x) (hp : |p| ≤ M)
    (hy : 0 ≤ y) : m - (M+ε)*B ≤ x := by
  have := mul_le_mul_of_nonneg_right
    (show -(M+ε) ≤ p+y-ε by linarith [(abs_le.mp hp).1]) hB
  linarith

end TetrominoDeposition.Exchange.Match
