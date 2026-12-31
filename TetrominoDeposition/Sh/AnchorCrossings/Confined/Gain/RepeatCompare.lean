/- Le Chen. D1–D3, IV.1. Compare charged heights and the local connections. Adapted from
Shells.Repeat.Compare. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.RepeatTrack
public import TetrominoDeposition.Shells.Repeat.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

namespace Repetition

open Variables (cut_endpoints join_endpoints stay)
open CuttingPlanarity (cutting)
open Repeat (Matches Price Sparse before_mono Graph time_mono)

variable {X : AxisZ} {τ : ℕ → ℝ} {Φ : ℝ → ℝ → ℝ}
  {Δ v a s L δ ε e κ K q β H g h r : ℝ} {n m : ℕ} {V : Finset ℤ} {x : ℕ → ↥V → Fin 3}
  {I₀ A B J : Set ℤ} {c : ℤ → ℝ}

lemma confined_of_reach (hloc : Local X Φ v a s L δ ε e κ I₀ (V : Set ℤ)) {b : Layer} {y z : ℤ}
    {p : History} (hp : Endpoints X none (before a) b y z p) (hy : y ∈ I₀)
    (hb : b ≤ before (a+s)) : p.Confined none (V : Set ℤ) := by
  intro d hd
  have h1 : before a ≤ d := hp.1.2.1.symm.trans_le hd.2.1
  have h0 : p.On none (before a) := ⟨.inl rfl, hp.1.2.1.le, h1.trans hd.2.2⟩
  have k := cut_endpoints (cutting X) hp.1.1 h0 hd h1
  have e1 : p.site (before a) = y := by
    rw [← hp.1.2.1, CuttingPlanarity.site_initial hp.1.1]; exact hp.2.1
  rw [e1] at k
  exact hloc.reach _ _ _ _ _ le_rfl ((hd.2.2.trans_eq hp.1.2.2).trans hb) k hy

/-- The charge of A is zero on A. -/
lemma low_start (hA : ∀ y ∈ A, c y = 0) {y : ↥V} (hy : (y:ℤ) ∈ A) :
    (cells V (v*Δ)).Low x (fun y => c y) 0 0 y := by
  refine ⟨fun _ => y, fun l _ hl => absurd hl (Nat.not_lt_zero _), rfl, 0, ⟨le_rfl, ?_⟩, ?_⟩
  · intro i j _ hij hj
    have : i = j := by omega
    subst this
    rw [Graph.cost, Finset.Ico_self, Finset.sum_empty]
  · simp [hA y hy]

/-- Heights in the graph, read on the clocks. -/
lemma low_height (hX : RegularAxis X) (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (hM : Matches X τ Δ n V x)
    (h0 : τ 0 = a) (hm : m ≤ n) {y : ↥V} (h : (cells V (v*Δ)).Low x (fun y => c y) r m y) :
    Height X v a c (τ m - a) y (r+2*(v*Δ)) := by
  obtain ⟨q, hf, rfl, ρ, hρ, hle⟩ := h
  obtain ⟨p, hp, hpk⟩ := track_peak hX hv hΔ hM hm hf hρ
  rw [h0] at hp
  refine ⟨q 0, p, by rwa [show a + (τ m - a) = τ m by ring], _, hpk, by linarith⟩

theorem low_next (hX : RegularAxis X) (hloc : Local X Φ v a s L δ ε e κ I₀ (V : Set ℤ))
    (hP : Price Φ K q β) (hv : 0 ≤ v) (hK : 0 ≤ K) (hq : 0 ≤ q) (hβ : 0 < β) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₀)
    (hlong : H + e < 3*β*L) (hcone : q*δ+1 ≤ κ*δ) (hqκ : q ≤ κ)
    (g₁ : 2*ε*(2*(H+e)) + 2*K + 4*e ≤ g) (g₂ : β + β*q*δ + v*δ + 4*e ≤ g)
    (hΔ : 0 ≤ Δ) (hM : Matches X τ Δ n V x)
    (hs : ∀ l < n, Sparse X (τ l) (τ (l+1)) (V : Set ℤ)) (h0 : τ 0 = a) (hn : τ n = a+s)
    (hr : r + 2*(v*Δ) ≤ H) (hg : g + 3*(v*Δ) ≤ h) (hm : m < n) {y z : ↥V}
    (hyz : |((z:ℤ):ℝ)-(y:ℤ)| ≤ 1) (hlow : (cells V (v*Δ)).Low x (fun y => c y) r m y) :
    (cells V (v*Δ)).Low x (fun y => c y) (r+h) (m+1) z := by
  have hc' := cutting X
  have t0 : a ≤ τ m := h0 ▸ hM.mono (Nat.zero_le _) hm.le
  have t1 : τ (m+1) ≤ a+s := hn ▸ hM.mono hm le_rfl
  have e1 := hM.step m hm
  obtain ⟨w, p, hp, ρ, hρ, hle⟩ := bead hX hloc hP hv hK hq hβ he hε hε' hδ hδL hc hc0 hI hlong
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

theorem low_stop (hX : RegularAxis X) (hloc : Local X Φ v a s L δ ε e κ I₀ (V : Set ℤ))
    (hP : Price Φ K q β) (hv : 0 ≤ v) (hβ : 0 < β) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hLs : L ≤ s) (hc0 : ∀ x, 0 ≤ c x) (hI : ∀ x, c x ≤ H → x ∈ I₀)
    (hA : ∀ x, c x ≤ H → ∃ x' ∈ A, β*|(x':ℝ)-x| ≤ c x) (hA0 : ∀ x ∈ A, x ∈ (V : Set ℤ))
    (hlong : H + e < 3*β*L) (hcone : q*L + H/β ≤ κ*L)
    (hΔ : 0 ≤ Δ) (hM : Matches X τ Δ n V x) (h0 : τ 0 = a) (hn : τ n = a+s)
    (hr : r + 2*(v*Δ) ≤ H) {y : ↥V} (hy : (y:ℤ) ∈ B)
    (hlow : (cells V (v*Δ)).Low x (fun y => c y) r n y) : Connects v a s (v*L+H) A B univ X := by
  have k := low_height hX hv hΔ hM h0 le_rfl hlow
  rw [hn, show a + s - a = s by ring] at k
  exact terminal hloc hP hv hβ hε' hδ hδL hLs hc0 hI hA hA0 hlong hcone hr hy k

/-- A confined connection on the clocks gives one in the graph. -/
theorem box_of_joined (hJ : J ⊆ (V : Set ℤ)) (hM : Matches X τ Δ n V x)
    (hs : ∀ l < n, Sparse X (τ l) (τ (l+1)) (V : Set ℤ)) (h0 : τ 0 = a) (hn : τ n = a+s)
    (h : Connects v a s r A B J X) :
    (cells V (v*Δ)).Box x n {y | (y:ℤ) ∈ A} {y | (y:ℤ) ∈ B} {y | (y:ℤ) ∈ J} r := by
  obtain ⟨p, hp, hA, hB, hconf, hpk⟩ := h
  have hp' : Endpoints X none (before (τ 0)) (before (τ n)) p.start p.finish p := by
    rw [h0, hn]; exact ⟨hp, rfl, rfl⟩
  obtain ⟨q, hsite, hf, hq⟩ := track_down hM le_rfl hs hp' (fun d hd => hJ (hconf d hd)) hpk
  refine ⟨q, hf, fun l hl => ?_, ?_, ?_, hq⟩
  · change (q l : ℤ) ∈ J
    rw [hsite l hl]
    refine hconf _ ⟨.inl rfl, hp'.1.2.1.trans_le (before_mono (hM.mono (Nat.zero_le _) hl)),
      (before_mono (hM.mono hl le_rfl)).trans_eq hp'.1.2.2.symm⟩
  · change (q 0 : ℤ) ∈ A
    rw [hsite 0 (Nat.zero_le _), ← hp'.1.2.1, CuttingPlanarity.site_initial hp'.1.1]; exact hA
  · change (q n : ℤ) ∈ B
    rw [hsite n le_rfl, ← hp'.1.2.2]; exact hB

end Repetition

end TetrominoDeposition.Sh.Crossing.Confined.Gain
