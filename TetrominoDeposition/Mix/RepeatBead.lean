/-
Le Chen. L:mix-repeat. The bound between neighbouring sites on one realization, uniformly in
the fraction. As `Shells.Repeat.bead`, with two changes. A short first piece is priced by an
assumed bound m, not by the speed times its length. The charge has a separate weight θ for
time, because time and distance scale differently in the fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Repeat.Bead
public import TetrominoDeposition.Shells.Variables.Extrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Repeated

open Cell (AxisZ)
open Shells Shells.Repeat
open Shells.Variables (cut_endpoints join_endpoints stay)
open Shells.CuttingPlanarity (cutting)

/-- The properties of the cost used here. Outside the cone of speed q the cost pays β per site and
θ β per unit of time. -/
structure Charge (Φ : ℝ → ℝ → ℝ) (K q β θ : ℝ) : Prop where
  nonneg : ∀ l z, 0 ≤ l → 0 ≤ Φ l z
  zero : ∀ l, 0 ≤ l → Φ l 0 = 0
  lip : ∀ l y z, 0 ≤ l → Φ l y ≤ Φ l z + K*|y-z|
  out : ∀ l z, 0 < l → q*l ≤ |z| → 4*β*(θ*l+|z|) ≤ Φ l z

/-- Every subcost of every path that starts in I at the time a and lasts at most T is at most m. -/
structure Brief (X : AxisZ) (v a T m : ℝ) (I : Set ℤ) : Prop where
  nonneg : 0 ≤ m
  peak : ∀ (t : ℝ) (x y : ℤ) (p : History), 0 ≤ t → t ≤ T →
    Endpoints X none (before a) (before (a+t)) x y p → x ∈ I → PeakAtMost v m p

variable {X : AxisZ} {Φ : ℝ → ℝ → ℝ} {v a s L δ ε e κ K q β θ m H g t r : ℝ} {I₀ I₁ : Set ℤ}
  {c : ℤ → ℝ} {y y' : ℤ}

lemma Brief.cost {T : ℝ} {I : Set ℤ} {x : ℤ} {p : History} (h : Brief X v a T m I) (ht : 0 ≤ t)
    (htT : t ≤ T) (hp : Endpoints X none (before a) (before (a+t)) x y p) (hx : x ∈ I) :
    p.cost v ≤ m := by
  have k := (h.peak t x y p ht htT hp hx).2 p.first p.last
    ⟨hp.1.1.1, le_rfl, hp.1.1.2.2.1⟩ ⟨hp.1.1.2.1, hp.1.1.2.2.1, le_rfl⟩ hp.1.1.2.2.1
  rwa [Shells.Variables.full_cut hp.1.1] at k

/-- Subcosts of a path that starts in I₀ at time a are at least -e, if they
are short. -/
lemma local_sub (h : Local X Φ v a s L δ ε e κ I₀ I₁) (hP : Charge Φ K q β θ) (hε : ε ≤ 1)
    {b d f u : Layer} {x z w : ℤ} {p p' : History} (hp : Endpoints X none (before a) b x z p)
    (hx : x ∈ I₀) (hp' : Endpoints X none b d z w p') (hd : d ≤ before (a+s))
    (hL : time d - time b ≤ L) (hf : p'.On none f) (hu : p'.On none u) (hfu : f ≤ u) :
    -e ≤ (p'.restrict f u).cost v := by
  have hb : before a ≤ b := by
    have := hp.1.1.2.2.1; rwa [hp.1.2.1, hp.1.2.2] at this
  have hbf : b ≤ f := hp'.1.2.1.symm.trans_le hf.2.1
  have hud : u ≤ d := hu.2.2.trans_eq hp'.1.2.2
  have h0 : p'.On none b := ⟨hp'.1.2.1 ▸ hp'.1.1.1, hp'.1.2.1.le, hbf.trans hf.2.2⟩
  have e0 : p'.site b = z := by
    rw [← hp'.1.2.1, CuttingPlanarity.site_initial hp'.1.1]; exact hp'.2.1
  have k1 := cut_endpoints (cutting X) hp'.1.1 h0 hf hbf
  rw [e0] at k1
  have hs := h.reach _ _ _ _ _ le_rfl ((hfu.trans hud).trans hd)
    (join_endpoints (cutting X) hp k1) hx
  have ht : time u - time f ≤ L := by linarith [time_mono hbf, time_mono hud]
  have k2 := h.low _ _ _ _ _ (hb.trans hbf) (hud.trans hd) ht
    (cut_endpoints (cutting X) hp'.1.1 hf hu hfu) hs
  have k3 := hP.nonneg (time u - time f) ((p'.site u:ℝ) - p'.site f)
    (by linarith [time_mono hfu])
  nlinarith

/-- E:tt-bead. H bounds the height, g is the allowed growth. -/
theorem bead (hX : RegularAxis X) (h : Local X Φ v a s L δ ε e κ I₀ I₁)
    (hb : Brief X v a δ m I₁) (hθ : 0 < θ)
    (hP : Charge Φ K q β θ) (hK : 0 ≤ K) (hq : 0 ≤ q) (hβ : 0 < β) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₀)
    (hlong : H + e < 3*β*(θ*L)) (hcone : q*δ+1 ≤ κ*δ) (hqκ : q ≤ κ)
    (g₁ : 2*ε*(2*(H+e)) + 2*K + 4*e ≤ g) (g₂ : β + β*q*δ + m + 4*e ≤ g)
    (ht : 0 ≤ t) (hts : t ≤ s) (hr : r ≤ H) (hy : |(y':ℝ)-y| ≤ 1)
    (hh : Height X v a c t y r) : Height X v a c t y' (r+g) := by
  obtain ⟨x, p, hp, ρ, hρ, hrρ⟩ := hh
  have hcut := cutting X
  have hm0 := hb.nonneg
  have hg : 0 ≤ g := le_trans (by positivity) g₂
  have hx0 : x ∈ I₀ := hI x (by linarith [hρ.1])
  have hρH : ρ ≤ H := by linarith [hc0 x]
  have hL : 0 < L := hδ.trans_le hδL
  have hend : before (a+t) ≤ before (a+s) := before_mono (by linarith)
  -- the last piece of length l, from time a+t-l at the site w
  have piece : ∀ l, 0 ≤ l → l ≤ t → ∃ w p₁ p₂,
      Endpoints X none (before a) (before (a+t-l)) x w p₁ ∧
      Endpoints X none (before (a+t-l)) (before (a+t)) w y p₂ ∧
      PeakAtMost v ρ (p₁.join p₂) ∧ p₂.cost v ≤ ρ ∧ w ∈ I₁ := by
    intro l hl hlt
    have hA : p.On none (before a) := ⟨.inl rfl, hp.1.2.1.le,
      (before_mono (by linarith)).trans_eq hp.1.2.2.symm⟩
    have hB : p.On none (before (a+t)) := ⟨.inl rfl,
      hp.1.2.1.trans_le (before_mono (by linarith)), hp.1.2.2.ge⟩
    have hM : p.On none (before (a+t-l)) := ⟨.inl rfl,
      hp.1.2.1.trans_le (before_mono (by linarith)),
      (before_mono (by linarith)).trans_eq hp.1.2.2.symm⟩
    have k1 := cut_endpoints hcut hp.1.1 hA hM (before_mono (by linarith))
    have k2 := cut_endpoints hcut hp.1.1 hM hB (before_mono (by linarith))
    have e1 : p.site (before a) = x := by
      rw [← hp.1.2.1, CuttingPlanarity.site_initial hp.1.1]; exact hp.2.1
    have e2 : p.site (before (a+t)) = y := by rw [← hp.1.2.2]; exact hp.2.2
    rw [e1] at k1; rw [e2] at k2
    refine ⟨_, _, _, k1, k2, ?_, hρ.2 _ _ hM hB (before_mono (by linarith)),
      h.reach _ _ _ _ _ le_rfl (before_mono (by linarith)) k1 hx0⟩
    have e3 := hcut.2.1 p none hp.1.1 _ hM
    rw [hp.1.2.1, hp.1.2.2] at e3
    rwa [e3]
  -- the last piece is long and slow
  have slow : ∀ l, δ ≤ l → l ≤ t → l ≤ L → ∀ w p₁ p₂,
      Endpoints X none (before a) (before (a+t-l)) x w p₁ →
      Endpoints X none (before (a+t-l)) (before (a+t)) w y p₂ →
      PeakAtMost v ρ (p₁.join p₂) → p₂.cost v ≤ ρ → w ∈ I₁ → |(y:ℝ)-w| ≤ q*l →
      Height X v a c t y' (r+g) := by
    intro l h1 h2 h3 w p₁ p₂ k1 k2 k3 k4 hw hs
    have hl : 0 < l := hδ.trans_le h1
    have tri : |(y':ℝ)-w| ≤ q*l+1 := by
      have : (y':ℝ)-w = (y'-y)+(y-w) := by ring
      rw [this]; linarith [abs_add_le ((y':ℝ)-y) (y-w)]
    have hin : |(y':ℝ)-w| ≤ κ*l := by
      have : (κ-q)*δ ≤ (κ-q)*l := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    obtain ⟨p', k5, k6⟩ := h.up (a+t-l) l w y' (by linarith) (by linarith) h1 h3 hw hin
    rw [show a+t-l+l = a+t by ring] at k5
    have k7 := h.low _ _ _ _ _ (before_mono (by linarith)) hend
      (show time (before (a+t)) - time (before (a+t-l)) ≤ L by
        change a+t-(a+t-l) ≤ L; linarith) k2 hw
    rw [show time (before (a+t)) - time (before (a+t-l)) = l by
      change a+t-(a+t-l) = l; ring] at k7
    have k8 := hP.lip l ((y':ℝ)-w) (y-w) hl.le
    rw [show (y':ℝ)-w-(y-w) = y'-y by ring] at k8
    have k9 := hP.nonneg l ((y:ℝ)-w) hl.le
    set F := Φ l ((y:ℝ)-w)
    have hF : F ≤ 2*(H+e) := by nlinarith
    have hK' : K*|(y':ℝ)-y| ≤ K := by nlinarith
    have hcost : p'.cost v ≤ p₂.cost v + (2*ε*(2*(H+e)) + 2*K + 2*e) := by
      have h4 : (1+ε)*Φ l ((y':ℝ)-w) ≤ (1+ε)*(F+K) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : ε*F ≤ ε*(2*(H+e)) := mul_le_mul_of_nonneg_left hF hε
      nlinarith
    have hH : 0 ≤ H := hρ.1.trans hρH
    refine ⟨x, _, join_endpoints hcut k1 k5, _,
      peak_replace hcut k1 k2 k5 he (by positivity) k3 hcost fun f u hf hu hfu =>
        local_sub h hP (by linarith) k1 hx0 k5 hend ?_ hf hu hfu, by linarith⟩
    change a+t-(a+t-l) ≤ L; linarith
  -- otherwise start at y' and stay
  have rest : t ≤ L → β*|(y:ℝ)-x| ≤ ρ + e + β*q*δ → Height X v a c t y' (r+g) := by
    intro htL hmove
    have tri : |(y':ℝ)-x| ≤ |(y:ℝ)-x| + 1 := by
      have : (y':ℝ)-x = (y'-y)+(y-x) := by ring
      rw [this]; linarith [abs_add_le ((y':ℝ)-y) (y-x)]
    have hcy : c y' ≤ c x + (ρ + e + β*q*δ + β) := by nlinarith [hc x y']
    have hy0 : y' ∈ I₀ := hI y' (by linarith)
    obtain ⟨p₀, k0, -⟩ := stay hX (a := before a) (b := before a) (.inl rfl) (.inl rfl)
      le_rfl y' v
    have hy1 : y' ∈ I₁ := h.reach _ _ _ _ _ le_rfl (before_mono (by linarith)) k0 hy0
    have short : ∃ p', Endpoints X none (before a) (before (a+t)) y' y' p' ∧
        p'.cost v ≤ m + e := by
      rcases le_total δ t with h1 | h1
      · obtain ⟨p', k1, k2⟩ := h.up a t y' y' le_rfl (by linarith) h1 htL hy1 (by
          rw [sub_self, abs_zero]; exact mul_nonneg (hq.trans hqκ) ht)
        rw [sub_self, hP.zero t ht] at k2
        exact ⟨p', k1, by linarith⟩
      · obtain ⟨p', k1, -⟩ := stay hX (a := before a) (b := before (a+t)) (.inl rfl)
          (.inl rfl) (before_mono (by linarith)) y' v
        exact ⟨p', k1, by linarith [hb.cost ht h1 k1 hy1]⟩
    obtain ⟨p', k1, k2⟩ := short
    refine ⟨y', p', k1, _, peak_of_cost hcut k1.1.1 he (by positivity) k2
      fun f u hf hu hfu => local_sub h hP (by linarith) k0 hy0 k1 hend ?_ hf hu hfu, by linarith⟩
    change a+t-a ≤ L; linarith
  rcases le_total L t with h1 | h1
  · obtain ⟨w, p₁, p₂, k1, k2, k3, k4, hw⟩ := piece L hL.le h1
    refine slow L hδL h1 le_rfl w p₁ p₂ k1 k2 k3 k4 hw ?_
    by_contra h2
    have k7 := h.low _ _ _ _ _ (before_mono (by linarith)) hend
      (show time (before (a+t)) - time (before (a+t-L)) ≤ L by
        change a+t-(a+t-L) ≤ L; linarith) k2 hw
    rw [show time (before (a+t)) - time (before (a+t-L)) = L by
      change a+t-(a+t-L) = L; ring] at k7
    have k8 := hP.out L _ hL (not_le.1 h2).le
    have k9 : 4*β*(θ*L) ≤ Φ L ((y:ℝ)-w) := le_trans (by nlinarith [abs_nonneg ((y:ℝ)-w)]) k8
    have : (1-ε)*(4*β*(θ*L)) ≤ (1-ε)*Φ L ((y:ℝ)-w) := mul_le_mul_of_nonneg_left k9 (by linarith)
    nlinarith [mul_pos hβ (mul_pos hθ hL)]
  · obtain ⟨w, p₁, p₂, k1, k2, k3, k4, hw⟩ := piece t ht le_rfl
    have hwx : w = x := by
      rw [show a+t-t = a by ring] at k1
      have h2 : p₁.steps = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
        have h3 := CuttingPlanarity.step_bounds k1.1.1 hd
        rw [k1.1.2.1, k1.1.2.2] at h3
        exact h3.1.not_ge h3.2
      have h4 := CuttingPlanarity.finish_delta k1.1.1
      rw [h2, k1.2.1, k1.2.2] at h4
      simpa [CuttingPlanarity.delta] using h4
    subst hwx
    by_cases h2 : |(y:ℝ)-w| ≤ q*t
    · by_cases h3 : δ ≤ t
      · exact slow t h3 le_rfl h1 w p₁ p₂ k1 k2 k3 k4 hw h2
      · refine rest h1 ?_
        have h4 : |(y:ℝ)-w| ≤ q*δ := h2.trans (mul_le_mul_of_nonneg_left (not_le.1 h3).le hq)
        nlinarith [hρ.1]
    · refine rest h1 ?_
      rcases ht.eq_or_lt with h0 | h0
      · subst h0
        have h3 : p.steps = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
          have h3 := CuttingPlanarity.step_bounds hp.1.1 hd
          rw [hp.1.2.1, hp.1.2.2, add_zero] at h3
          exact h3.1.not_ge h3.2
        have h4 := CuttingPlanarity.finish_delta hp.1.1
        rw [h3, hp.2.1, hp.2.2] at h4
        have h5 : y = w := by simpa [CuttingPlanarity.delta] using h4
        exact absurd (by rw [h5]; simp) h2
      · have k7 := h.low _ _ _ _ _ (before_mono (by linarith)) hend
          (show time (before (a+t)) - time (before (a+t-t)) ≤ L by
            change a+t-(a+t-t) ≤ L; linarith) k2 hw
        rw [show time (before (a+t)) - time (before (a+t-t)) = t by
          change a+t-(a+t-t) = t; ring] at k7
        have k8 := hP.out t _ h0 (not_le.1 h2).le
        have hz := abs_nonneg ((y:ℝ)-w)
        have k9 : 4*β*|(y:ℝ)-w| ≤ Φ t ((y:ℝ)-w) := le_trans (by
          nlinarith [mul_nonneg hβ.le (mul_nonneg hθ.le ht)]) k8
        have k10 := mul_le_mul_of_nonneg_left k9 (show 0 ≤ 1-ε by linarith)
        have k11 : 0 ≤ β*q*δ := by positivity
        nlinarith [mul_nonneg hβ.le hz]

end TetrominoDeposition.Mix.Repeated
