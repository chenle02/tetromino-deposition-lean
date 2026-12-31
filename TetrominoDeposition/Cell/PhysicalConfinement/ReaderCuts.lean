/-
Le Chen. Closed spans test both faces of the physical cuts. Book, Chapter 16
(E:tt-strip, E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderPosition

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {n : Counts} {a : Bits} {x y q : ℤ} {t : Time} {l : List ℤ} {z b ζ : ℝ}

lemma above (r t : Time) : Ioc 0 t ∩ Ioi r = Ioc r t := by
  ext u
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨bot_le.trans_lt h.1,h.2⟩,h.1⟩⟩

/-- The ordinary face is a prefix test, and the other face is obtained
as its constant left limit, or its specified fallback at time zero. -/
lemma cuts_iff (h : Route n (marks a) 0 y (Ioc 0 t) l x q) :
    inPhysicalStrip n (marks a) 0 t z b ζ l x y q ↔
      avoids (excluded t z b ζ) n a true t y l := by
  unfold inPhysicalStrip
  rw [zero_add]
  constructor
  · intro hs
    apply avoids_of_kept h (top := true) (t := t) rfl
    intro r hr p e he i d hi
    obtain ⟨j,l₁,l₂,d₁,d₂,h₁,h₂,he',heq⟩ := cut_route bot_le hr h
    rw [above] at hi
    rw [(StripPath.agree hi h₁ (he.symm.trans he')).1]
    exact not_lt.mpr (hs r false j ⟨bot_le,hr⟩ ⟨l₁,l₂,d₂,d₁,h₁,h₂,he',heq⟩)
  intro ha
  have hk : kept (excluded t z b ζ) n a y (Ioc 0 t) t l := kept_of_avoids ha
  have ho (r : Time) (hr : r ≤ t) (i : ℤ)
      (hc : modOrdCut n (marks a) 0 t l x y q r i) : r ∉ excluded t z b ζ i := by
    obtain ⟨p,e,d,_,hp,_,he,_⟩ := hc
    exact hk r hr p e he i d (by rw [above]; exact hp)
  intro r e i hr hc
  apply le_of_not_gt
  change r ∉ excluded t z b ζ i
  cases e with
  | false => exact ho r hr.2 i hc
  | true =>
    rcases hc with ⟨_,hc⟩ | ⟨s,_,hs,hc⟩
    · exact ho r hr.2 i hc
    exact keep_limit hs fun u hu =>
      ho u (hu.2.le.trans hr.2) i (hc u hu.1 hu.2 bot_le)

/-- Age zero is the physical output. -/
lemma output_bound (h : Route n (marks a) 0 y (Ioc 0 t) l x q)
    (hs : inPhysicalStrip n (marks a) 0 t z b ζ l x y q) :
    |(y:ℝ) - z| ≤ 4 * ζ * b ^ 2 := by
  unfold inPhysicalStrip at hs
  rw [zero_add] at hs
  have hz : Route n (marks a) t y (Ioc t t) [] y 0 := .stop (by simp)
  simpa [modBackAge] using hs t false y ⟨bot_le,le_rfl⟩
    ⟨[],l,0,q,hz,h,rfl,(add_zero q).symm⟩

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
