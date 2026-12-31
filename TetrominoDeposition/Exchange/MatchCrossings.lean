/-
Le Chen. The crossings of the four strips along the prescribed lines, and the whole
comparison path through a window site in the changed clocks. The ends of the lines at the
witnesses are sites divided by W, so rounding gives these sites back, and two lines with a
common end meet at the same site. Book, Chapter 16, E:tt-offsets and "A comparison through a
specified site".
-/
module

public import TetrominoDeposition.Exchange.MatchThrough
public import TetrominoDeposition.Exchange.MatchCarry

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

lemma round_site {W : ℝ} (hW : 0 < W) (x : ℤ) : round (W*((x:ℝ)/W)) = x := by
  rw [mul_div_cancel₀ _ hW.ne',round_intCast]

/-- A crossing of the strip from a to b, between the rounded ends of its line. -/
lemma crossing {S : Scales} {v a d e s r b : ℝ} {l : Datum} {X : AxisZ}
    (h : Follows S v a r d e s l X) (hb : a+d*r = b) :
    ∃ p, Endpoints X none (before a) (before b) (round (S.W r*l.1)) (round (S.W r*l.2.1)) p ∧
      p.cost v ≤ (-s + l.2.2 + e)*S.B r := by
  obtain ⟨p,hp,h1,h2,-,h3⟩ := h
  exact ⟨p,⟨hb ▸ hp,h1,h2⟩,h3⟩

/-- The comparison path of the changed system t through the site b at the time m. The outer
pieces u and w end and start at the sites x₁ and x₇ of the witnesses of k at -2r and 2r, the
middle pieces at the sites x₃ and x₅ of those of l at -r/2 and r/2. The lines 1 and 2 meet at
the end z of strip 1, the lines 3 and 4 at the end z' of strip 3. -/
theorem compare_lines {t : System} {S : Scales} {J : Bool} {x₀ x₁ x₃ b x₅ x₇ x₈ : ℤ}
    {v g r m k κ pk qk pl ql e ε z z' : ℝ} {σ : Fin 4 → ℝ} {u n₀ n₁ w : History}
    (hW : 0 < S.W r) (ho : Windows.Offered t J x₀ g)
    (h0 : Endpoints t.axis none (before (-t.cut.1)) (before (-(2*r))) x₀ x₁ u)
    (f1 : Follows S v (-(2*r)) r 1 e (σ 0) (x₁/S.W r,z,-pk) t.axis)
    (f2 : Follows S v (-r) r (1/2) e (σ 1) (z,x₃/S.W r,pl) t.axis)
    (h3 : Endpoints t.axis none (before (-(r/2))) (before m) x₃ b n₀)
    (h4 : Endpoints t.axis none (before m) (before (r/2)) b x₅ n₁)
    (f3 : Follows S v (r/2) r (1/2) e (σ 2) (x₅/S.W r,z',ql) t.axis)
    (f4 : Follows S v r r 1 e (σ 3) (z',x₇/S.W r,-qk) t.axis)
    (h6 : Endpoints t.axis none (before (2*r)) (before t.rest) x₇ x₈ w)
    (c0 : u.cost v - g ≤ k - κ + pk * S.B r)
    (c3 : n₀.cost v + n₁.cost v ≤ (-pl - ql + ε) * S.B r)
    (c6 : w.cost v ≤ κ + qk * S.B r) :
    Through t v J m b g (k - (∑ i, σ i) * S.B r + (4*e+ε) * S.B r) := by
  obtain ⟨p1,e1,d1⟩ := crossing f1 (b := -r) (by ring)
  obtain ⟨p2,e2,d2⟩ := crossing f2 (b := -(r/2)) (by ring)
  obtain ⟨p3,e3,d3⟩ := crossing f3 (b := r) (by ring)
  obtain ⟨p4,e4,d4⟩ := crossing f4 (b := 2*r) (by ring)
  simp only [round_site hW] at e1 e2 e3 e4
  rw [Fin.sum_univ_four]
  exact compare_through ho h0 e1 e2 h3 h4 e3 e4 h6 c0 d1 d2 c3 d3 d4 c6

end TetrominoDeposition.Exchange.Match
