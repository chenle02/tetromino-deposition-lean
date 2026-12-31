/-
Le Chen. Proof of SiteReturn, the choice of constants. The slab of length ℓ has a lower part
of length about c₅ b² ℓ for the connection to z, and the return uses the rest. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SiteReturnTests

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Rate Return Slab SiteReturn

universe u

theorem siteReturn : SiteReturnSupply.{u} := by
  intro α hα hconn I hI ⟨σ,cI,CI,hσ,hσ1,hcI,hCI,hB⟩ hdouble hret
  obtain ⟨D₄,C₄,c₄,hD₄,hC₄,hc₄,hconn⟩ := hconn
  obtain ⟨D₃,C₃,hD₃,hC₃,hret⟩ := hret
  let κ : ℝ := 1 / (10^5 * 289)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ^2 ≤ 1/100 := by dsimp only [κ]; norm_num
  let θ := c₄ * κ^D₄
  have hθ : 0 < θ := mul_pos hc₄ (Real.rpow_pos_of_pos hκ _)
  let cm := min c₄ 1
  have hcm : 0 < cm := lt_min hc₄ one_pos
  have hcm₁ : cm ≤ c₄ := min_le_left _ _
  have hcm₂ : cm ≤ 1 := min_le_right _ _
  have C0 : 0 < C₄ := by linarith
  let c₅ := cm * κ^2 / (8*C₄)
  have hc₅ : 0 < c₅ := by positivity
  have hCc : C₄ * c₅ = cm * κ^2 / 8 := by dsimp only [c₅]; field_simp
  have hCc₁ : C₄ * c₅ ≤ 1/800 := by
    rw [hCc]
    have : cm * κ^2 ≤ 1 * (1/100) := mul_le_mul hcm₂ hκ1 (by positivity) (by norm_num)
    linarith
  have hc₅1 : c₅ ≤ 1/800 := (le_mul_of_one_le_left hc₅.le hC₄).trans hCc₁
  let c₀ := min 1 (c₄*c₅/2)
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  obtain ⟨E,hE,hEb⟩ := small_power (c := cI/4) (θ := θ/2) (by positivity) (by positivity) hD₄
  let A := 1.75 * CI + 1
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  refine ⟨c₀,E,297*A + C₄,hc₀,min_le_left _ _,hE,by linarith,fun ρ hρ hρ1 => ?_⟩
  let D := D₃ + D₄ + 2
  obtain ⟨η,hη,hη1,hlen⟩ := lengths_exist hσ hσ1 hcI hCI hB hdouble (show 0 < D by positivity) hρ
  refine ⟨η,hη,hη1,fun L hL => ?_⟩
  obtain ⟨K',-,K₅,K₆,K₇,-⟩ := above_five (2/c₅*(C₄ + 2*C₄/c₄)) (2*C₃/c₅) (2*C₃) 0
  obtain ⟨K₁₀,-,K₈,K₉,-,-⟩ := above_five K' (10^5) 0 0
  obtain ⟨K,-,K₀,K₂,K₃,K₄⟩ := above_five K₁₀ (C₄ * κ^(-D₄)) (6*C₃/(c₄*κ^2)) (4*C₄/θ)
  have K₁ : 2*C₃ ≤ K := by linarith
  have K0 : 0 < K := by linarith
  obtain ⟨C',H,hC',hH,hlen⟩ := hlen L K hL (by linarith)
  obtain ⟨H₁,hH₁,hsmall⟩ := gain_small (C := C') hη hcI
  refine ⟨C',max H H₁,hC',hH.trans (le_max_left _ _),fun h hh => ?_⟩
  obtain ⟨b,hb,hb2,hI2,hbK,hlen⟩ := hlen h ((le_max_left _ _).trans hh)
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨w,l₀,hw,hl₀,hwb,hlb,hret⟩ := hret b hb hb2 hI2
  have pD : 0 < b^(-D) := Real.rpow_pos_of_pos hb _
  have hKD : 2*C₃ * b^(-D₃) ≤ K * b^(-D) := by
    refine mul_le_mul K₁ (Real.rpow_le_rpow_of_exponent_ge hb hb1 ?_)
      (Real.rpow_nonneg hb.le _) (by linarith)
    dsimp only [D]; linarith
  have p₃ : 1 ≤ b^(-D₃) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith)
  have q₃ : 1 ≤ C₃ * b^(-D₃) := one_le_mul_of_one_le_of_one_le hC₃ p₃
  have hwK : (w:ℝ) ≤ K * b^(-D) := by linarith
  obtain ⟨m,hm,hle⟩ := hlen w l₀ hw hl₀ hwK (by linarith)
  obtain ⟨-,-,hρb,-,hwh,hℓ1,hLh,hLh2,hX,hXC⟩ := hle
  have hh1 : 1 ≤ h := (hH.trans (le_max_left _ _)).trans hh
  have ℓ1 : (1:ℝ) ≤ ((m*l₀ : ℕ):ℝ) := by exact_mod_cast hℓ1
  have hhℓ : 2*h ≤ ((m*l₀ : ℕ):ℝ) := by
    have k₁ : h ≤ L*h := le_mul_of_one_le_left (by linarith) hL
    have k₂ : b*((m*l₀ : ℕ):ℝ) ≤ 1/2*((m*l₀ : ℕ):ℝ) := mul_le_mul_of_nonneg_right hb2 (by linarith)
    linarith
  have hy0 : 0 ≤ h^(1/2 : ℝ) := by positivity
  have hyh : h^(1/2 : ℝ) * h^(1/2 : ℝ) = h := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hyK : K ≤ h^(1/2 : ℝ) := (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by dsimp only [D]; linarith))).trans hbK
  have hyh' : h^(1/2 : ℝ) ≤ h := Real.rpow_le_self_of_one_le hh1 (by norm_num)
  have hKℓ : K * b^(-D) ≤ ((m*l₀ : ℕ):ℝ) := hbK.trans (by linarith)
  have low : ∀ e ≤ D, K ≤ b^e * ((m*l₀ : ℕ):ℝ) :=
    fun e he => length_power (by linarith) hb hb1 hKℓ he
  have hpow : ∀ {c' q : ℝ}, 0 < c' → q/c' ≤ K → q * b^(-D₃) ≤ c' * (b^2 * ((m*l₀ : ℕ):ℝ)) := by
    intro c' q hc' hq
    have g₁ := (div_le_iff₀ hc').1 (hq.trans (low (2+D₃) (by dsimp only [D]; linarith)))
    have g₄ : b^(-D₃) * b^(2+D₃) = b^2 := by
      rw [← Real.rpow_add hb, ← Real.rpow_two]; congr 1; ring
    calc q * b^(-D₃) ≤ b^(2+D₃) * ((m*l₀ : ℕ):ℝ) * c' * b^(-D₃) := by gcongr
      _ = c' * (b^(-D₃) * b^(2+D₃) * ((m*l₀ : ℕ):ℝ)) := by ring
      _ = c' * (b^2 * ((m*l₀ : ℕ):ℝ)) := by rw [g₄]
  have hb2ℓ : b^2 * ((m*l₀ : ℕ):ℝ) ≤ ((m*l₀ : ℕ):ℝ) :=
    mul_le_of_le_one_left (by linarith) (pow_le_one₀ hb.le hb1)
  have hBK : K ≤ b^2 * ((m*l₀ : ℕ):ℝ) := by
    have := low 2 (by dsimp only [D]; linarith)
    rwa [Real.rpow_two] at this
  have hu : c₅ * (b^2 * ((m*l₀ : ℕ):ℝ)) ≤ 1/800 * ((m*l₀ : ℕ):ℝ) :=
    mul_le_mul hc₅1 hb2ℓ (by positivity) (by norm_num)
  obtain ⟨m₁,m₂,hcut,ha₁,ha₂⟩ := cut_units (m := m) (u := c₅ * (b^2 * ((m*l₀ : ℕ):ℝ))) hl₀ (by
      have := hpow hc₅ (show 2*C₃/c₅ ≤ K by linarith)
      linarith) (by linarith)
  have hret₁ := hret m₁ (by
    have e : ((m₂*l₀ : ℕ):ℝ) + ((m₁*l₀ : ℕ):ℝ) = ((m*l₀ : ℕ):ℝ) := by exact_mod_cast hcut
    linarith)
  have hret := hret m (by linarith)
  have hIb := hB b hb hb1
  have hbL := hsmall h L b ((m*l₀ : ℕ):ℝ) (I b) ((le_max_right _ _).trans hh) hb hLh hIb.1
    (by linarith) hXC
  generalize m*l₀ = ℓ at *
  generalize m₂*l₀ = a at *
  generalize m₁*l₀ = c at *
  have hac : (a:ℝ) + c = ℓ := by exact_mod_cast hcut
  let X := ℓ * I b
  have X5 : 10^5 ≤ X := by dsimp only [X]; linarith
  have hB2 : b^2 * ℓ ≤ 2*h := by
    calc b^2 * ℓ = b * (b*ℓ) := by ring
      _ ≤ b * (2*L*h) := by gcongr
      _ = 2*h*(L*b) := by ring
      _ ≤ 2*h*1 := by gcongr
      _ = 2*h := by ring
  have hCa : C₄ * a ≤ cm * κ^2 / 8 * (b^2 * ℓ) := by
    calc C₄ * a ≤ C₄ * (c₅ * (b^2 * ℓ)) := by gcongr
      _ = C₄ * c₅ * (b^2 * ℓ) := by ring
      _ = _ := by rw [hCc]
  have hCa₁ : C₄ * a ≤ h/400 := by
    refine hCa.trans ?_
    rw [← hCc]
    calc C₄ * c₅ * (b^2 * ℓ) ≤ 1/800 * (2*h) := by gcongr
      _ = h/400 := by ring
  let w' := w + ⌈C₄ * a⌉₊
  have hw'₁ : (w':ℝ) ≤ w + C₄ * a + 1 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ C₄ * (a:ℝ) by positivity)).le
    dsimp only [w']; push_cast; linarith
  have hw'₂ : C₄ * a ≤ w' := by
    have := Nat.le_ceil (C₄ * (a:ℝ))
    have hw0 : (0:ℝ) ≤ w := w.cast_nonneg
    dsimp only [w']; push_cast; linarith
  have hw'h : (w':ℝ) + 1 ≤ h := by
    have g : (w:ℝ) ≤ h^(1/2 : ℝ) := hwK.trans hbK
    have : (10^5:ℝ) * h^(1/2 : ℝ) ≤ h := by
      calc (10^5:ℝ) * h^(1/2 : ℝ) ≤ h^(1/2 : ℝ) * h^(1/2 : ℝ) := by gcongr; linarith
        _ = h := hyh
    linarith
  refine ⟨b,w',ℓ,⟨hb,hb2,hρb,by dsimp only [w']; omega,hw'h,hℓ1,hLh,hLh2,hX,hXC⟩,?_⟩
  have hI0 : 0 ≤ I b := le_trans (by positivity) hIb.1
  have hIC : I b ≤ CI := hIb.2.trans
    (mul_le_of_le_one_right hCI.le (Real.rpow_le_one hb.le hb1 (by linarith)))
  intro Ω _ μ _ N M hcl v δ s₀ x
  have hℓc : (((ℓ:ℕ):Time):ℝ) = ℓ := NNReal.coe_natCast ℓ
  have ha₃ : C₄ + 2*C₄/c₄ ≤ a := by
    have g : 2/c₅*(C₄ + 2*C₄/c₄) ≤ b^2 * ℓ := by linarith
    have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ c₅/2 by positivity)
    have e : c₅/2 * (2/c₅*(C₄ + 2*C₄/c₄)) = C₄ + 2*C₄/c₄ := by field_simp
    linarith
  have ha₄ : 2*C₄ ≤ c₄ * a := by
    have g := mul_le_mul_of_nonneg_left ha₃ hc₄.le
    have e : c₄ * (C₄ + 2*C₄/c₄) = c₄*C₄ + 2*C₄ := by field_simp
    have : 0 < c₄*C₄ := by positivity
    linarith
  have ha₅ : C₄ ≤ a := by
    have : 0 < 2*C₄/c₄ := by positivity
    linarith
  obtain ⟨G,hG,hGp⟩ := joined_test (w' := w') (b := b) (δ := δ) (J := I b) (X := X) hc₄ hconn
    (fun r i => by
      obtain ⟨F,hF,hP⟩ := hret₁ r i
      exact ⟨F,hF,fun Ω' _ P' _ N' B' h' => ⟨(hP Ω' P' N' B' h').1,(hP Ω' P' N' B' h').2.1⟩⟩)
    hcut (by
      have : (0:ℝ) ≤ a := a.cast_nonneg
      dsimp only [X]; gcongr; linarith) ha₅ ha₄ (Nat.le_add_right _ _) hw'₂ (by
      have g₁ : b^3 ≤ b^2 := pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      calc δ * (ℓ:ℝ) ≤ c₄*c₅/2 * b^2 * ℓ := by
            dsimp only [δ]; gcongr; exact min_le_right _ _
        _ = c₄ * (c₅ * (b^2 * ℓ) / 2) := by ring
        _ ≤ c₄ * a := by gcongr) (by
      calc (1 + b) * (a:ℝ) ≤ 2 * (1/800 * (b^2 * ℓ)) := by
            gcongr
            · linarith
            · exact ha₂.trans (by gcongr)
        _ = 1/400 * b * (b * ℓ) := by ring
        _ ≤ 1/400 * 1 * (b * ℓ) := by gcongr
        _ ≤ 0.03 * b * ℓ := by
            have : 0 ≤ b * (ℓ:ℝ) := mul_nonneg hb.le (by linarith)
            linarith) s₀ x
  have hκbD : κ^D₄ * b^D₄ = (κ*b)^D₄ := (Real.mul_rpow hκ.le hb.le).symm
  let T := θ/2 * (b^D₄ * ℓ)
  have eb := hEb b hb hb2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδb : δ ≤ b := by
    have g₁ : b^3 ≤ b := pow_le_of_le_one hb.le hb1 (by norm_num)
    calc δ ≤ 1 * b^3 := by dsimp only [δ]; gcongr; exact min_le_left _ _
      _ ≤ b := by linarith
  refine tests_of_base (w := w) (w' := w') (X := X) (CI := CI) (T := T) (Z := b^E * ℓ) hcl hG hGp
    (fun Ω' _ P' _ N' B' h' i => ?_) (connection_at (κ := κ) hα hD₄ hC₄ hc₄ hconn rfl hb hb1
      ?_ ?_ ?_ hcl s₀ x) rfl X5 ?_ hCI rfl hC₄ ?_ ?_ (by linarith) ?_ ?_ ?_ ?_
  · obtain ⟨F',-,hP⟩ := hret s₀ i
    refine (hP Ω' P' N' B' h').2.2.2.trans (le_of_eq ?_)
    rw [hℓc]; congr 3; dsimp only [X]; ring
  · have g₂ : b^(-D₄) ≤ b^(-D) :=
      Real.rpow_le_rpow_of_exponent_ge hb hb1 (by dsimp only [D]; linarith)
    calc C₄ * (κ*b)^(-D₄) = C₄ * κ^(-D₄) * b^(-D₄) := by rw [Real.mul_rpow hκ.le hb.le]; ring
      _ ≤ K * b^(-D) := by gcongr
      _ ≤ ℓ := hKℓ
  · have g₁ := hpow (show 0 < c₄*κ^2 by positivity) K₃
    have g₂ : cm * κ^2 / 8 * (b^2 * ℓ) ≤ c₄ * κ^2 / 8 * (b^2 * ℓ) := by gcongr
    have g₃ : 0 ≤ c₄ * κ^2 * (b^2 * ℓ) := by positivity
    calc (w':ℝ)+1 ≤ c₄ * κ^2 * (b^2 * ℓ) := width_total hw'₁
          (width_half hwb q₃ (by rw [← mul_assoc]; exact g₁))
          (hCa.trans (g₂.trans (le_of_eq (by ring)))) g₃
      _ = c₄ * (κ*b)^2 * ℓ := by ring
  · rw [← hκbD]; exact le_of_eq (by dsimp only [T, θ]; ring)
  · calc X ≤ ℓ * CI := by dsimp only [X]; gcongr
      _ = CI * ℓ := by ring
  · have : h ≤ X^2 := by
      rw [← hyh, sq]; exact mul_le_mul hX hX hy0 (by linarith)
    push_cast; linarith
  · push_cast; linarith
  · have := (div_le_iff₀ hθ).1 (K₄.trans (low D₄ (by dsimp only [D]; linarith)))
    dsimp only [T]; linarith
  · calc b^E * ℓ ≤ cI/4 * b^2 * ℓ := by gcongr; exact eb.1
      _ = ℓ * (cI * b^2) / 4 := by ring
      _ ≤ ℓ * I b / 4 := by gcongr; exact hIb.1
  · calc b^E * ℓ ≤ θ/2 * b^D₄ * ℓ := by gcongr; exact eb.2
      _ = T := by dsimp only [T]; ring
  · gcongr

end TetrominoDeposition.Cell
