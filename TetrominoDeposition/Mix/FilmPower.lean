/-
Le Chen. L:mix-repeat. The power bound of `power_limit` on the film of a diagram, stated for
the event of one copy of the clocks. What is left to supply are the cost estimates on a good
event and the constants. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmJoined
public import TetrominoDeposition.Mix.RepeatLimit
import TetrominoDeposition.Shells.Repeat.Closure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Repeated

open Ages (Diagram)
open Shells Shells.Repeat
open Shells.Interior (grid GridExact)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Two independent copies of the clocks, for the positive and the negative times. -/
def copies : S × S → Cell.AxisZ := Prod.map (Cell.stored X.N X.B) (Cell.stored X.N X.B)

lemma copies_meas : Measurable (copies X) :=
  (Cell.stored_meas X.clocks).prodMap (Cell.stored_meas X.clocks)

/-- The film is regular, quiet at the grid times, and exact on every grid. -/
lemma copies_regular {a T : ℝ} (hT : 0 < T) (V : Finset ℤ) : ∀ᵐ w ∂X.law.prod X.law,
    RegularAxis (copies X w) ∧ Quiet a (a + T) (copies X w) ∧
      ∀ n, GridExact a (a + T) n V (copies X w) := by
  have hex := Interior.grid_exact X.clocks (by linarith : a < a + T)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae X.clocks),
    Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae X.clocks), hex,
    rational_quiet X.clocks] with w hx hy he hr
  obtain ⟨n, b, hn, e₁⟩ := hx
  obtain ⟨m, c, hm, e₂⟩ := hy
  exact ⟨⟨n, m, b, c, hn, hm, Prod.ext e₁ e₂⟩, ⟨fun n => (he n).1, hr⟩, fun n => (he n).2 V⟩

/-- The cells of a grid are independent. -/
lemma copies_grid {a T : ℝ} (hT : 0 < T) (V : Finset ℤ) (n : ℕ) :
    ((X.law.prod X.law).map (copies X)).map (grid a (a + T) n V) =
      Measure.pi fun i => ((X.law.prod X.law).map (copies X)).map
        fun Y => grid a (a + T) n V Y i := by
  have hs := Cell.stored_meas X.clocks
  have := Interior.grid_law X.clocks (by linarith : a < a + T) n V
  dsimp only at this
  rwa [Measure.map_prod_map X.law X.law hs hs] at this

variable {Φ : ℝ → ℝ → ℝ} {e s L δ ε er κ Kc q β θ m₀ M₁ H g h ε₀ : ℝ} {k : ℕ}
  {V : Finset ℤ} {I₀ U W J : Set ℤ} {c : ℤ → ℝ}

/-- **The power bound for one copy**, from the cost estimates on a good event of the film. The
heights h and M₁ + H are costs of the film, d times smaller than the sticky ones. -/
theorem power_joined (he : 0 ≤ e) (hs : 0 < s) {Good : Set (S × S)}
    (hgood : (X.law.prod X.law).real Goodᶜ ≤ ε₀)
    (hloc : ∀ w ∈ Good, RegularAxis (copies X w) →
      Local (copies X w) Φ (launchSpeed X) (-(X.physical (e + s) : ℝ)) (s / X.α) L δ ε er κ I₀
        (V : Set ℤ) ∧
      Brief (copies X w) (launchSpeed X) (-(X.physical (e + s) : ℝ)) δ m₀ (V : Set ℤ) ∧
      Brief (copies X w) (launchSpeed X) (-(X.physical (e + s) : ℝ)) L M₁ (V : Set ℤ))
    (hθ : 0 < θ) (hP : Charge Φ Kc q β θ) (hv : 0 ≤ launchSpeed X) (hK : 0 ≤ Kc) (hq : 0 ≤ q)
    (hβ : 0 < β) (her : 0 ≤ er)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L) (hLs : L ≤ s / X.α)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x) (hcU : ∀ x ∈ U, c x = 0)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₀) (hU : ∀ x, c x ≤ H → ∃ x' ∈ U, β*|(x':ℝ)-x| ≤ c x)
    (hJV : J ⊆ (V : Set ℤ)) (hUJ : U ⊆ J)
    (hlong : H + er < 3*β*(θ*L)) (hcone : q*δ+1 ≤ κ*δ) (hcone' : q*L + H/β ≤ κ*L) (hqκ : q ≤ κ)
    (g₁ : 2*ε*(2*(H+er)) + 2*Kc + 4*er ≤ g) (g₂ : β + β*q*δ + m₀ + 4*er ≤ g)
    (hh : 0 ≤ h) (hg0 : 0 ≤ g) (hH : 4*k*h < H) (hg : g < h) :
    X.law.real (joinedIn X e (e + s) U W univ (X.d * (M₁ + H)))ᶜ ≤
      X.law.real (joinedIn X e (e + s) U W J (X.d * h))ᶜ ^ k + ε₀ := by
  have hd : X.d ≠ 0 := (Real.sqrt_pos.2 X.pos).ne'
  have hT : 0 < s / X.α := div_pos hs X.pos
  refine power_copy X he hs.le ?_
  rw [mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ hd]
  exact power_limit (copies_meas X) hT (copies_regular X hT V) (copies_grid X hT V) hgood hloc hθ
    hP hv hK hq hβ her hε hε' hδ hδL hLs hc hc0 hcU hI hU hJV hUJ hlong hcone hcone' hqκ g₁ g₂ hh
    hg0 hH hg

end TetrominoDeposition.Mix.Repeated
