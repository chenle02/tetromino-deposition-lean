/-
Le Chen. L:mix-repeat. The heights in the finite graph grow slowly, and stay high on B if no
connection exists on the clocks. As in `Shells.Repeat.Compare`, with the assumed bounds for
the first short pieces. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTerminal
public import TetrominoDeposition.Shells.Repeat.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Repeated

open Cell (AxisZ)
open Shells Shells.Repeat
open Shells.Variables (cut_endpoints join_endpoints stay)
open Shells.CuttingPlanarity (cutting)

variable {X : AxisZ} {τ : ℕ → ℝ} {Φ : ℝ → ℝ → ℝ}
  {Δ v a s L δ ε e κ K q β θ m₀ M H g h r : ℝ} {n m : ℕ} {V : Finset ℤ} {x : ℕ → ↥V → Fin 3}
  {I₀ A B J : Set ℤ} {c : ℤ → ℝ}

/-- One step of the mesh raises a height by at most h. -/
theorem low_next (hX : RegularAxis X) (hloc : Local X Φ v a s L δ ε e κ I₀ (V : Set ℤ))
    (hb : Brief X v a δ m₀ (V : Set ℤ)) (hθ : 0 < θ)
    (hP : Charge Φ K q β θ) (hv : 0 ≤ v) (hK : 0 ≤ K) (hq : 0 ≤ q) (hβ : 0 < β) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₀)
    (hlong : H + e < 3*β*(θ*L)) (hcone : q*δ+1 ≤ κ*δ) (hqκ : q ≤ κ)
    (g₁ : 2*ε*(2*(H+e)) + 2*K + 4*e ≤ g) (g₂ : β + β*q*δ + m₀ + 4*e ≤ g)
    (hΔ : 0 ≤ Δ) (hM : Matches X τ Δ n V x)
    (hs : ∀ l < n, Sparse X (τ l) (τ (l+1)) (V : Set ℤ)) (h0 : τ 0 = a) (hn : τ n = a+s)
    (hr : r + 2*(v*Δ) ≤ H) (hg : g + 3*(v*Δ) ≤ h) (hm : m < n) {y z : ↥V}
    (hyz : |((z:ℤ):ℝ)-(y:ℤ)| ≤ 1) (hlow : (cells V (v*Δ)).Low x (fun y => c y) r m y) :
    (cells V (v*Δ)).Low x (fun y => c y) (r+h) (m+1) z := by
  have hc' := cutting X
  have t0 : a ≤ τ m := h0 ▸ hM.mono (Nat.zero_le _) hm.le
  have t1 : τ (m+1) ≤ a+s := hn ▸ hM.mono hm le_rfl
  have e1 := hM.step m hm
  obtain ⟨w, p, hp, ρ, hρ, hle⟩ := bead hX hloc hb hθ hP hK hq hβ he hε hε' hδ hδL hc hc0 hI hlong
    hcone hqκ g₁ g₂ (by linarith) (by linarith) hr hyz (low_height hX hv hΔ hM h0 hm.le hlow)
  rw [show a + (τ m - a) = τ m by ring] at hp
  obtain ⟨p', hp', -⟩ := stay hX (a := before (τ m)) (b := before (τ (m+1))) (.inl rfl) (.inl rfl)
    (before_mono e1.1.le) z v
  have hj := join_endpoints hc' hp hp'
  have hpk := peak_join hc' hp hp' hρ
    (peak_duration (L := Δ) hv hp' (by change τ (m+1) - τ m ≤ Δ; exact e1.2.le) hΔ)
  have hw : w ∈ I₀ := hI w (by linarith [hρ.1])
  have hconf := confined_of_reach hloc hj hw (before_mono t1)
  rw [← h0] at hj
  obtain ⟨q', hsite, hf, hq'⟩ := track_down hM hm hs hj hconf hpk
  have s0 : ((q' 0 : ↥V) : ℤ) = w := by
    rw [hsite 0 (Nat.zero_le _), ← hj.1.2.1, CuttingPlanarity.site_initial hj.1.1]; exact hj.2.1
  have s1 : q' (m+1) = z := by
    apply Subtype.ext
    rw [hsite (m+1) le_rfl, ← hj.1.2.2]; exact hj.2.2
  refine ⟨q', hf, s1, _, hq', ?_⟩
  change c (q' 0) + _ ≤ _
  rw [s0]; linarith

/-- A small height at the last time gives a connection on the clocks. -/
theorem low_stop (hX : RegularAxis X) (hloc : Local X Φ v a s L δ ε e κ I₀ (V : Set ℤ))
    (hb : Brief X v a L M (V : Set ℤ)) (hθ : 0 < θ)
    (hP : Charge Φ K q β θ) (hv : 0 ≤ v) (hβ : 0 < β) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hLs : L ≤ s) (hc0 : ∀ x, 0 ≤ c x) (hI : ∀ x, c x ≤ H → x ∈ I₀)
    (hA : ∀ x, c x ≤ H → ∃ x' ∈ A, β*|(x':ℝ)-x| ≤ c x) (hA0 : ∀ x ∈ A, x ∈ (V : Set ℤ))
    (hlong : H + e < 3*β*(θ*L)) (hcone : q*L + H/β ≤ κ*L)
    (hΔ : 0 ≤ Δ) (hM : Matches X τ Δ n V x) (h0 : τ 0 = a) (hn : τ n = a+s)
    (hr : r + 2*(v*Δ) ≤ H) {y : ↥V} (hy : (y:ℤ) ∈ B)
    (hlow : (cells V (v*Δ)).Low x (fun y => c y) r n y) : Joined v a s (M+H) A B X := by
  have k := low_height hX hv hΔ hM h0 le_rfl hlow
  rw [hn, show a + s - a = s by ring] at k
  exact terminal hloc hP hb hθ hβ hε' hδ hδL hLs hc0 hI hA hA0 hlong hcone hr hy k

end TetrominoDeposition.Mix.Repeated
