/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Polynomial ticket range after translation. Start
bound as in I12d. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofLongBand
public import TetrominoDeposition.Sh.UprightRefillProofReplacement

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b : ℝ} {d : Data} {o : Cut}

lemma start_bound {C₀ c₀ : ℝ} (hd : d.Allowed S C₀ c₀) (i : ℤ) (hi : d.starts i) :
    |(i:ℝ)| ≤ C₀ * d.n^d.a * S.W d.n := by
  obtain ⟨-,-,-,-,hor,hgap⟩ := hd
  have hj : (0:ℝ) ≤ d.list.j ∧ (d.list.j:ℝ) ≤ C₀*d.n^d.a*S.W d.n := by
    rcases hor with hz|⟨k,hk⟩
    · let k : Fin d.list.size := ⟨0,d.list.nonempty⟩
      have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
      constructor
      · simp [hz]
      linarith [(hgap k).2.2,show (d.list.j:ℝ) = 0 by simp [hz]]
    · have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
      constructor <;> linarith [(hgap k).2.2,show (d.list.site k:ℝ) = 0 by simp [hk]]
  rcases hi with rfl|⟨k,rfl⟩
  · rw [abs_of_nonneg hj.1]; exact hj.2
  have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
  exact abs_le.mpr ⟨by linarith [(hgap k).2.2],ht.le.trans hj.2⟩

lemma ticket_size (hs : S.Physical g) (hd : Regime S ρ ζ d) (ho : o ∈ bulk d.n d.H ρ)
    (ht : S.t₀ ≤ d.n) (hW : 4*S.W S.t₀ ≤ d.n) (hn : 2 ≤ d.n)
    (J : Bool) (i : Fin (Box.listOf d J).size) :
    Variables.nearSite (d.n^(8:ℝ)) ((Box.listOf d J).site i-o.2) := by
  have h₁ := hd.1.1
  have h₀ := zero_lt_one.trans_le h₁
  have hi : d.starts ((Box.listOf d J).site i) := by
    cases J
    · exact .inl rfl
    · exact .inr ⟨i,rfl⟩
  have h₃ : d.n^d.a ≤ d.n := by
    refine (Real.rpow_le_rpow_of_exponent_le h₁ ?_).trans_eq (Real.rpow_one d.n)
    have ht' : eta S ≤ 1 - 2*S.b := min_le_right _ _
    linarith [hs.b_pos,hd.1.2.2.2.1.2]
  have h₄ : 4*S.W d.n ≤ d.n*d.n := by
    calc _ ≤ 4*(d.n/S.t₀*S.W S.t₀) := by gcongr; exact hs.upperWidth le_rfl ht
         _ = d.n/S.t₀ * (4*S.W S.t₀) := by ring
         _ ≤ d.n*d.n := by
           have := hs.W_pos hs.t₀_pos
           exact mul_le_mul (div_le_self h₀.le hs.t₀_ge) hW (by positivity) h₀.le
  have hs' : |((Box.listOf d J).site i:ℝ)| ≤ d.n^(4:ℝ) := by
    refine (start_bound hd.1 _ hi).trans ?_
    calc 4*d.n^d.a*S.W d.n = d.n^d.a * (4*S.W d.n) := by ring
       _ ≤ d.n*(d.n*d.n) := mul_le_mul h₃ h₄ (by have := hs.W_pos h₀; positivity) h₀.le
       _ = d.n^(3:ℝ) := by norm_num;ring
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  rw [Variables.nearSite,Int.cast_sub]
  refine (abs_sub _ _).trans ((add_le_add hs' ho.2.2).trans ?_)
  have h₂ : 2 ≤ d.n^(4:ℝ) := hn.trans (Real.self_le_rpow_of_one_le h₁ (by norm_num))
  rw [← two_mul,show (8:ℝ) = 4+4 by norm_num,Real.rpow_add h₀]
  gcongr

lemma prepare (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (b : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → Regime S ρ ζ d →
    ∀ o ∈ bulk d.n d.H ρ, ∀ j ∈ scales ρ d.n, Ready d S o (radius j) (cap b d.n) := by
  filter_upwards [Box.slack_scale hs hρ b,Box.slack_scale hs hρ 0,
    eventually_ge_atTop S.t₀,eventually_ge_atTop (4*S.W S.t₀),eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0:ℝ) < 1-ρ/2 by linarith [hρ.2])).eventually_ge_atTop 16,
    (tendsto_rpow_atTop (show (0:ℝ) < ρ/8 by linarith [hρ.1])).eventually_ge_atTop 60]
      with n hcap h1 ht hw hn h16 h60
  rintro d rfl hd o ho j hj
  have h₁ := hd.1.1
  obtain ⟨hl,hu⟩ := (Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4)
    (by linarith [hρ.2]) (by linarith [hρ.1]) h₁ j).mp hj
  have hr : 16 ≤ radius j := h16.trans hl
  have hW : 1 ≤ S.B (radius j) := by simpa [cap] using (h1 j hj).2
  have hleft : 60*radius j ≤ o.1 := by
    calc _ ≤ d.n^(ρ/8)*d.n^(1-ρ/4) :=
            mul_le_mul h60 hu (by linarith) (by linarith)
         _ = d.n^(1-ρ/8) := by
           rw [← Real.rpow_add (zero_lt_one.trans_le h₁)]
           congr 1
           ring
         _ ≤ _ := ho.1
  exact ⟨hr,one_le_pow₀ hW,(hcap j hj).2,hleft,by linarith [ho.2.1],
    hd.1.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)),
    ticket_size hs hd ho ht hw hn⟩

end TetrominoDeposition.Sh.Upright.Refill
