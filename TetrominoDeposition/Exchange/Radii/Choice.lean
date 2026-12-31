/-
Le Chen. `ChoiceSupply`: the discarded sets, the meetings at the list of radii and the
visit of the originals to the windows, from X07 (proved) and X08 (a hypothesis here). Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.ChoiceTarget
public import TetrominoDeposition.Exchange.Radii.Discard
import TetrominoDeposition.Exchange.Radii.Visit
import TetrominoDeposition.Exchange.Radii.Meet
import TetrominoDeposition.Exchange.Radii.Films
import TetrominoDeposition.Exchange.OptionsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Graphical (Counts)

/-- About a cut of the bulk, all radii of the list have room on both sides. -/
lemma bulk_room {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, ∀ (A : ℝ), ∀ o ∈ bulk n A ρ,
    ∀ r : ℝ, r ≤ (n:ℝ)^(1-ρ/4) → 8*r ≤ o.1 ∧ 8*r ≤ A - o.1 := by
  filter_upwards [(nat_power (show 0 < ρ/8 by positivity)).eventually_ge_atTop 8,
    eventually_ge_atTop 1] with n h1 h2 A o ho r hr
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have e : (n:ℝ)^(1-ρ/8) = (n:ℝ)^(ρ/8) * (n:ℝ)^(1-ρ/4) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have h3 : 8 * (n:ℝ)^(1-ρ/4) ≤ (n:ℝ)^(1-ρ/8) := by
    rw [e]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 : 8*r ≤ o.1 := by linarith [ho.1]
  exact ⟨h4, by linarith [ho.2.1]⟩

theorem choiceSupply (many : ManySupply.{0}) : ChoiceSupply := by
  classical
  intro α hα μ _ N B hR h' f Q v S hS hV hD hI hE
  obtain ⟨ρ₀, hρ1, hρ2, H⟩ := optionsSupply α hα Clock μ N B hR.clocks S hS hD
  refine ⟨ρ₀, hρ1, hρ2, ?_⟩
  intro b b₀ ρ ζ g η good hb hbb hρ hρ₀ hζ hζρ hη hηa hηb hg hgρ hgζ hG F hreg hST hLB C hC
    D₀ hD₀
  have hρh : ρ < 1/2 := by linarith
  have ha2 : S.a < 1/2 := hS.ab.trans hS.b_lt
  have hg2 : g ≤ 1/2 := by nlinarith
  obtain ⟨c₁, K₁, E₁, Z₁, hc₁, hK₁, O1, O2⟩ := H b b₀ ρ ζ g η good hb hbb hρ hρ₀ hζ hζρ hη hηa
    hηb hg hgρ hgζ hG hST hLB.1 hLB.2
  obtain ⟨ξ, hξ, M1⟩ := many α hα Clock μ N B hR.clocks S hS (films_reads hR hV) hI hE b ρ ζ g η
    good hb hρ hρh hζ hζρ hη hηa hηb hg hgρ hgζ hG hLB.2 D₀ (1/50) hD₀ (by norm_num)
    (by norm_num)
  refine ⟨min ξ 1, lt_min hξ one_pos, min_le_right _ _, fun w hw => ?_⟩
  obtain ⟨ξ', hξ', hξξ, c₂, K₂, hc₂, hK₂, M2⟩ := M1 w hw
  refine ⟨min ξ' 1, lt_min hξ' one_pos, min_le_min_right _ hξξ, ?_⟩
  obtain ⟨E₂, Z₂, M3⟩ := pick M2
  have S1 : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      Small F μ ρ c₁ K₁ n (E₁ n l) (Z₁ n l) := O1.mono fun n h l hl =>
    ⟨(h l hl).1, (h l hl).2.1, (h l hl).2.2.1, (h l hl).2.2.2.1⟩
  have S2 : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      Small F μ ρ c₂ K₂ n (E₂ n l) (Z₂ n l) := M3.mono fun n h l hl =>
    ⟨(h l hl).1, (h l hl).2.1, (h l hl).2.2.1, (h l hl).2.2.2.1⟩
  refine ⟨fun n l => gone F ρ n (E₁ n l) (E₂ n l) (Z₁ n l) (Z₂ n l),
    gone_discarded hc₁ hc₂ hK₁ hK₂ S1 S2, ?_⟩
  intro D h τ Λ δ hδ hh hhδ hh16 hτ hΛ hΛD
  filter_upwards [O1, O2 8 1 Λ δ w le_rfl one_pos hδ hw, M3, S1, S2, bulk_room hρ,
    cost_big hS b₀ (5/τ) (show (0:ℝ) < 3/4 by norm_num),
    cost_big hS b (2/τ) (show (0:ℝ) < 3/4 by norm_num), sites_room hS hg2,
    eventually_ge_atTop 2] with n o1 o2 m3 s1 s2 room big₀ big sites hn l hl
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hlog : 0 < Real.log (2+n) := Real.log_pos (by linarith)
  have hL : 0 < Real.log (2+n) ^ b₀ := Real.rpow_pos_of_pos hlog _
  have hRb : 0 < Real.log (2+n) ^ b := Real.rpow_pos_of_pos hlog _
  have hx : ∀ x ∈ undiscarded F (fun n l => gone F ρ n (E₁ n l) (E₂ n l) (Z₁ n l) (Z₂ n l)) ρ n l,
      ∀ k, clockAt x k ∉ E₁ n (l k) ∧ clockAt x k ∉ E₂ n (l k) ∧
        (cutAt x k, clockAt x k) ∉ Z₁ n (l k) ∧ (cutAt x k, clockAt x k) ∉ Z₂ n (l k) := by
    intro x hx k
    have := (hx k).2.1
    simp only [gone, mem_ofPred_eq, not_or] at this
    exact this.2
  have rad (i : Fin (Ordered.dyadicCount n ρ)) :
      (n:ℝ)^(1-ρ/2) ≤ Variables.radius (level ρ n i) ∧
        Variables.radius (level ρ n i) ≤ (n:ℝ)^(1-ρ/4) :=
    radius_range (by linarith) hn1 (level_mem i)
  have low (i : Fin (Ordered.dyadicCount n ρ)) :
      (n:ℝ)^(3/4:ℝ) ≤ Variables.radius (level ρ n i) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans (rad i).1
  have slack (i : Fin (Ordered.dyadicCount n ρ)) :
      5 * Real.log (2+n) ^ b₀ ≤ τ * S.B (Variables.radius (level ρ n i)) := by
    have := mul_le_mul_of_nonneg_left (big₀ _ (low i)) hτ.le
    have e : τ * (5/τ * Real.log (2+n)^b₀ + 5/τ) = 5 * Real.log (2+n)^b₀ + 5 := by field_simp
    linarith
  have slack' (i : Fin (Ordered.dyadicCount n ρ)) :
      1 + 2 * Real.log (2+n) ^ b ≤ τ * S.B (Variables.radius (level ρ n i)) := by
    have := mul_le_mul_of_nonneg_left (big _ (low i)) hτ.le
    have e : τ * (2/τ * Real.log (2+n)^b + 2/τ) = 2 * Real.log (2+n)^b + 2 := by field_simp
    linarith
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < Variables.radius (level ρ n i) :=
    pow_pos two_pos _
  refine
    { regular := undiscarded_meas hreg fun k => gone_meas (s1 _ (hl k)) (s2 _ (hl k))
      support := undiscarded_support
        (bad := fun n l => gone F ρ n (E₁ n l) (E₂ n l) (Z₁ n l) (Z₂ n l)) hreg hL
        fun k q hq => by
          by_contra hc
          exact hq (Or.inl hc)
      meetings := fun x hxV k => ?_
      slack := slack
      original := fun x hxV i k => ?_
      visit := fun x hxV i k => ?_ }
  · obtain ⟨-, e2, -, e4⟩ := hx x hxV k
    have e := failures_card (fun j => unmet C (F.N n) N B l S D₀ (min ξ 1) (min ξ' 1) w
      (Variables.radius j) k) ρ n x
    refine (Nat.mul_le_mul_left 50 e.le).trans ?_
    by_cases hA : (systemAt C (F.N n) N B l x k).Admissible
    · have key := (m3 _ (hl k)).2.2.2.2 _ e2 _ (hxV k).1 e4 (hxV k).2.2
        (systemAt C (F.N n) N B l x k).axis hA
      dsimp only at key
      rw [indices_card] at key
      have hsub : ((Variables.indices (1-ρ/2) (1-ρ/4) n).filter fun j => x ∈ unmet C (F.N n) N B
          l S D₀ (min ξ 1) (min ξ' 1) w (Variables.radius j) k).card ≤
          ((Variables.indices (1-ρ/2) (1-ρ/4) n).filter fun j => let r := Variables.radius j
            ¬ (systemAt C (F.N n) N B l x k).MeetsMany r (S.W r) (S.B r) D₀ ξ ξ' w).card := by
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, fun g => hj.2.2 (meets_mono (hS.pos _ (pow_pos two_pos _)).le
          (min_le_left _ _) (min_le_left _ _) g)⟩
      have h1 := (Nat.cast_le (α := ℝ).2 hsub).trans key
      have h2 : (50:ℝ) * (((Variables.indices (1-ρ/2) (1-ρ/4) n).filter fun j => x ∈ unmet C
          (F.N n) N B l S D₀ (min ξ 1) (min ξ' 1) w (Variables.radius j) k).card : ℝ) ≤
          (Ordered.dyadicCount n ρ : ℝ) := by linarith
      exact_mod_cast h2
    · rw [Finset.filter_false_of_mem fun j _ g => hA g.1]
      simp
  · intro s r hA hu
    obtain ⟨e1, -, e3, -⟩ := hx x hxV k
    obtain ⟨p1, p2⟩ := (o1 _ (hl k)).2.2.2.2 _ e1 _ (hxV k).1 e3 (hxV k).2.2
    have near := p2 s.axis hA
    obtain ⟨r1, r2⟩ := room _ _ (hxV k).1 _ (rad i).2
    obtain ⟨w1, w2⟩ := allowed_window (hl k) sites
    have hcut : |((cutAt x k).2:ℝ)| ≤ (n:ℝ)^(4:ℝ) := (hxV k).1.2.2
    have hsum : (n:ℝ)^(2:ℝ)+(n:ℝ)^(4:ℝ) ≤ (n:ℝ)^(6:ℝ) := by
      have e2 : (n:ℝ)^(2:ℝ) = (n:ℝ)^2 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 2
      have e4 : (n:ℝ)^(4:ℝ) = (n:ℝ)^4 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 4
      have e6 : (n:ℝ)^(6:ℝ) = (n:ℝ)^6 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 6
      rw [e2, e4, e6]
      have a1 : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn1 (by norm_num)
      have a2 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
      have a3 : (n:ℝ)^6 = (n:ℝ)^2*(n:ℝ)^4 := by ring
      have a4 : (0:ℝ) ≤ (n:ℝ)^4 := by positivity
      rw [a3]
      nlinarith
    have site : ∀ z : ℤ, z ∈ siteWindow 0 ((n:ℝ)^(2:ℝ)) →
        |(z:ℝ) - (cutAt x k).2| ≤ (n:ℝ)^(6:ℝ) := by
      intro z hz
      change |(z:ℝ) - 0| ≤ _ at hz
      rw [sub_zero] at hz
      exact (abs_sub _ _).trans (by linarith)
    exact
      { good := hA
        room := ⟨r1, r2, Real.rpow_le_rpow_of_exponent_le hn1
          (show 1+ζ ≤ 6 by linarith)⟩
        sites := ⟨fun j => site _ (w1 j), site _ w2⟩
        paths := p1.mono (by linarith [slack i])
        options := fun o ho J p c hp => ((near o ho J p c hp).1).trans
          (add_le_add le_rfl (slack' i))
        meets := by
          by_contra hc
          exact hu ⟨hA, hc⟩ }
  · intro s r hA hP
    obtain ⟨e1, -, e3, -⟩ := hx x hxV k
    obtain ⟨r1, r2⟩ := room _ _ (hxV k).1 _ (rad i).2
    have st := o2 _ (hl k) _ e1 _ (hxV k).1 e3 (hxV k).2.2 s.axis hA _ (level_mem i) hP h hh hhδ
      (by linarith)
    have hhr : h*r ≤ 8*r := mul_le_mul_of_nonneg_right (by linarith) (hr i).le
    exact ⟨⟨hhr.trans r1, hhr.trans r2⟩, stays_catches (hr i) (pow_pos (hS.pos _ (hr i)) 2) hh
      (by linarith) hΛD (hhr.trans r1) (hhr.trans r2) st⟩

end TetrominoDeposition.Exchange.Radii
