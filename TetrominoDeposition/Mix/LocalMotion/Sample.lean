/-
Le Chen. Motion test: on one sample with good clocks, the comparison of
L:mix-a12 for the winners of the whole flat age t. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Compare
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section

open Set

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Time good)
open Cell (exactDepth)
open Ages (Diagram)
open Bridge (score_line score_sites)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- The motion test holds at (y,t) for the last r units: every winner of the age t moves by at
most δ r there and has centred reward within δ r of r g(0). -/
def Steady (δ : ℝ) (t r : Time) (y : ℤ) (ω : S) : Prop :=
  ∀ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y,
    p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 y ω →
      |(p.2.1 : ℝ) - (y : ℝ)| ≤ δ * (r : ℝ) ∧ |p.2.2 - (r : ℝ) * X.speed 0| ≤ δ * (r : ℝ)

/-- A route is no better than the score between its end sites. -/
lemma route_le (hn : good (X.N ω)) (a p : Time) {y : ℤ} {c : List ℤ × ℤ × ℝ}
    (hf : (noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y).Finite)
    (hc : c ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y) :
    ∃ q, X.HasScore a p 0 c.2.1 y ω q ∧ c.2.2 ≤ q := by
  let A := (fun b : List ℤ × ℤ × ℝ => b.2.2 + 0 * ((c.2.1 : ℝ) - y)) ''
    {b ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y | b.2.1 = c.2.1}
  have hA : A.Finite := (hf.subset (sep_subset _ _)).image _
  have hm : c.2.2 + 0 * ((c.2.1 : ℝ) - y) ∈ A := ⟨c, ⟨hc, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := hA.exists_maximal ⟨_, hm⟩
  have hg : IsGreatest A q := ⟨hq.1, fun b hb => (le_total b q).elim id fun h => hq.2 hb h⟩
  refine ⟨q, (score_sites X hn a p c.2.1 y 0 q).mpr hg, ?_⟩
  simpa using hg.2 hm

/-- The good event of L:mix-a12: three straight scores of the last r units, the depth of the
search, and the oscillation of the earlier profile. -/
theorem steady_of {t r : Time} (hrt : r ≤ t) {y : ℤ} {κ h ε δ C₀ : ℝ}
    (hn : good (X.N ω)) (hx : exactDepth (X.N ω))
    (hf : (noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y).Finite)
    (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1) (hκ : κ ≤ δ * h / 16) (hε : ε = δ * h / 100)
    (h0 : X.speed 0 * r - ε * r ≤ X.score (↑(t - r)) r 0 y ω)
    (hp : X.score (↑(t - r)) r h y ω ≤ r * (X.speed 0 + κ + ε))
    (hm : X.score (↑(t - r)) r (-h) y ω ≤ r * (X.speed 0 + κ + ε))
    (hd : ∀ x q, X.HasScore (↑(t - r)) r 0 x y ω q → |(x : ℝ) - y| ≤ C₀ * r)
    (he : ∀ z : ℤ, |(z : ℝ) - y| ≤ C₀ * r →
      |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω| ≤ ε * r) :
    Steady X δ t r y ω := by
  have ht : t - r + r = t := tsub_add_cancel_of_le hrt
  have htR : ((t - r : Time) : ℝ) + r = t := by exact_mod_cast ht
  have hf' := hf
  rw [← ht] at hf'
  simp only [add_tsub_cancel_right] at hf'
  let R : ℤ → ℝ → Prop := fun z q =>
    ∃ c, (c, z, q) ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) (t - r + r) y
  have line u := score_line X hn hx (t - r) r y u
  have low : ∀ z q, R z q → X.score 0 (↑(t - r)) 0 z ω + q ≤ X.score 0 (t : ℝ) 0 y ω := by
    rintro z q ⟨c, hc⟩
    obtain ⟨b, hb, hqb⟩ := route_le X hn (t - r) r hf' hc
    obtain ⟨x, hs⟩ := Diagram.score_winner hn hx 0 (↑(t - r)) 0 z
    have hb' : X.HasScore (0 + ((t - r : Time) : ℝ)) r 0 z y ω b := by simpa using hb
    obtain ⟨Q, hQ, hle⟩ := hs.join hb' hn le_rfl (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [htR] at hQ
    have := hQ.le_score hn hx
    dsimp only at hqb
    linarith
  have near : ∀ z q, R z q → |(z : ℝ) - y| ≤ C₀ * r := by
    rintro z q ⟨c, hc⟩
    obtain ⟨b, hb, -⟩ := route_le X hn (t - r) r hf' hc
    exact hd z b hb
  have start : ∃ z q, R z q ∧ X.speed 0 * r - ε * r ≤ q := by
    obtain ⟨⟨c, z, q⟩, hc, he⟩ := (line 0).1
    refine ⟨z, q, ⟨c, hc⟩, h0.trans (le_of_eq ?_)⟩
    simpa using he.symm
  have tilt : ∀ z q, R z q → q + h * |(z : ℝ) - y| ≤ r * (X.speed 0 + κ + ε) := by
    rintro z q ⟨c, hc⟩
    have h1 := (line h).2 ⟨_, hc, rfl⟩
    have h2 := (line (-h)).2 ⟨_, hc, rfl⟩
    dsimp only at h1 h2
    rcases abs_cases ((z : ℝ) - y) with ⟨hz, -⟩ | ⟨hz, -⟩ <;> rw [hz] <;> linarith
  rintro ⟨c, z, q⟩ hc hw
  rw [← ht] at hc
  simp only [add_tsub_cancel_right] at hc
  exact winner_near (NNReal.coe_nonneg r) hδ hh hh1 hκ hε low near start tilt he ⟨c, hc⟩ hw

end TetrominoDeposition.Mix.LocalMotion
