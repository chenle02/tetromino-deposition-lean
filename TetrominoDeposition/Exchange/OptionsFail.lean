/-
Le Chen. Proof of the bound of the failure test in one cylinder. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFailTarget
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Shells.Diameter.Prices

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace TetrominoDeposition.Exchange.FailBox

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)

variable {m : ℕ} {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {X : AxisZ} {p q : History}

/-- In a smaller class a maximum is attained, if it is in the larger one: rewards are
integers and there are finitely many prices, so few scores lie above a given one. -/
lemma attained_sub {P Q : History → Prop} (hPQ : ∀ p, Q p → P p) {M s : ℝ}
    (hM : Maximum P (Pairs ends r) ↑M) (hs : Scores Q (Pairs ends r) p s) :
    ∃ z : ℝ, z ≤ M ∧ Maximum Q (Pairs ends r) ↑z := by
  have hm := (Diameter.maximum_iff.mp hM).2
  let Z := {t : ℝ | (∃ q, Scores Q (Pairs ends r) q t) ∧ s ≤ t}
  have hZ : Z.Finite := by
    have hf : (⋃ k : Fin m, (fun j : ℤ => r k + (j:ℝ)) '' Icc ⌈s - r k⌉ ⌊M - r k⌋).Finite :=
      finite_iUnion fun k => (finite_Icc _ _).image _
    refine hf.subset ?_
    rintro t ⟨⟨q,hq⟩,hst⟩
    have htM := hm q t ⟨hPQ q hq.1,hq.2⟩
    obtain ⟨-,x,⟨k,-,rfl⟩,rfl⟩ := hq
    refine mem_iUnion.mpr ⟨k,q.reward,⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,rfl⟩ <;> linarith
  obtain ⟨z,hz,hzm⟩ := hZ.exists_maximalFor id Z ⟨s,⟨p,hs⟩,le_rfl⟩
  have hmax : ∀ t ∈ Z, t ≤ z := fun t ht => by
    by_contra! hh
    exact absurd (hzm ht hh.le) (not_le.mpr hh)
  obtain ⟨q,hq⟩ := hz.1
  refine ⟨z,hm q z ⟨hPQ q hq.1,hq.2⟩,Diameter.maximum_iff.mpr ⟨⟨q,hq⟩,fun q' t ht => ?_⟩⟩
  rcases le_total s t with h | h
  · exact hmax t ⟨⟨q',ht⟩,h⟩
  · exact h.trans hz.2

lemma window_mono {y a b : ℝ} (h : a ≤ b) : siteWindow y a ⊆ siteWindow y b :=
  fun _ hi => le_trans hi h

/-- A tested path is tested in a narrower cylinder that still contains it. -/
lemma retained_sub {a t y W W' w w' b b' : ℝ} (hW : W' ≤ W) (hw : w ≤ w') (hw' : w' ≤ W')
    (hb : b ≤ b') (h : Interior.Retained a t y W w b ends r X p) :
    Interior.Retained a t y W' w' b' ends r X p := by
  obtain ⟨⟨d,⟨M,s,hM,hs,rfl⟩,hd⟩,hc⟩ := h
  have hc' : p.Confined none (siteWindow y w') := fun c hp => window_mono hw (hc c hp)
  have hs' : Scores (Interior.Confined a t y W' X) (Pairs ends r) p s :=
    ⟨⟨hs.1.1,fun c hp => window_mono hw' (hc' c hp)⟩,hs.2⟩
  obtain ⟨z,hz,hm⟩ := attained_sub (P := Interior.Confined a t y W X)
    (fun q hq => ⟨hq.1,fun c hp => window_mono hW (hq.2 c hp)⟩) hM hs'
  exact ⟨⟨z-s,⟨z,s,hm,hs',rfl⟩,by linarith⟩,hc'⟩

lemma fail_sub {a t y W W' w w' b b' h h' l : ℝ} (hW : W' ≤ W) (hw : w ≤ w') (hw' : w' ≤ W')
    (hb : b ≤ b') (hh : h' ≤ h) (hf : Interior.Fail a t y W w b h l ends r X) :
    Interior.Fail a t y W' w' b' h' l ends r X := by
  obtain ⟨p,q,hp,hq,hn⟩ := hf
  refine ⟨p,q,retained_sub hW hw hw' hb hp,retained_sub hW hw hw' hb hq,fun hk => hn ⟨?_,hk.2⟩⟩
  exact fun c h1 h2 => (hk.1 c h1 h2).trans hh

/-- The mesh of the radius: the largest multiple of 1/48 below D s keeps the paths
within (D-1) s at distance 1/24. -/
lemma mesh {D s : ℝ} (hD : 1 < D) (hs : 1/12 ≤ s) (hs1 : s ≤ 1) :
    ∃ k ∈ Finset.range (⌊48*D⌋₊+1), 1/24 < (k:ℝ)/48 ∧ (k:ℝ)/48 ≤ D*s ∧
      (D-1)*s ≤ (k:ℝ)/48 - 1/24 := by
  have h0 : 0 ≤ 48*(D*s) := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (48*(D*s))
  have h3 : 1/12 < D*s := by nlinarith
  refine ⟨⌊48*(D*s)⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)),?_,?_,?_⟩
  · nlinarith
  · linarith
  · linarith
  · linarith

end TetrominoDeposition.Exchange.FailBox

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)
open FailBox

theorem failSupply : FailSupply := by
  intro μ _ S v hS hI D τ ω l hD hτ hω hl hl2
  have hβ : l/12 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  let I := Finset.range (⌊48*D⌋₊+1)
  have h1 : ∀ k : ℕ, ∃ σ : ℝ, 0 < σ ∧ (1/24 < (k:ℝ)/48 → ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, Interior.Priced μ a t y ((k:ℝ)/48*S.W t)
        (((k:ℝ)/48-1/24)*S.W t) (σ*S.B t) (ω/12*S.W t) (l/12*t) τ ends) := by
    intro k
    by_cases hk : 1/24 < (k:ℝ)/48
    · obtain ⟨σ,h,h'⟩ := hI (k/48) (1/24) (l/12) τ (ω/12) (by norm_num) hk hβ hτ (by positivity)
      exact ⟨σ,h,fun _ => h'⟩
    · exact ⟨1,one_pos,fun h => absurd h hk⟩
  choose σ hσ hP using h1
  have hI0 : I.Nonempty := ⟨0,by simp [I]⟩
  obtain ⟨k₀,hk₀,hmin⟩ := I.exists_min_image σ hI0
  refine ⟨min 1 (σ k₀/2),lt_min one_pos (half_pos (hσ _)),min_le_left _ _,?_⟩
  have h2 : ∀ᶠ t : ℝ in atTop, ∀ k ∈ I, 1/24 < (k:ℝ)/48 → ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, Interior.Priced μ a t y ((k:ℝ)/48*S.W t)
        (((k:ℝ)/48-1/24)*S.W t) (σ k*S.B t) (ω/12*S.W t) (l/12*t) τ ends := by
    refine (Filter.eventually_all_finset I).mpr fun k _ => ?_
    by_cases hk : 1/24 < (k:ℝ)/48
    · exact (hP k hk).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h => absurd h hk
  have h3 : Tendsto (fun r : ℝ => 12*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h3.eventually h2,eventually_ge_atTop S.t₀] with r hr hr0 u y m ends
  have hpos : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr0)
  have hle : r ≤ 12*r := by linarith
  have hW : 0 < S.W r := pow_pos (hS.pos r hpos) 2
  have hW2 : 0 < S.W (12*r) := hW.trans_le (width_mono hS hpos hle)
  have hW3 : S.W (12*r) ≤ 12*S.W r := by
    have := width_ratio hS hr0 hle
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at this
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := mesh (s := S.W r/S.W (12*r)) hD
    (by rw [le_div_iff₀ hW2]; linarith) ((div_le_one hW2).mpr (width_mono hS hpos hle))
  rw [← mul_div_assoc,le_div_iff₀ hW2] at hk2
  rw [← mul_div_assoc,div_le_iff₀ hW2] at hk3
  have hB : S.B r ≤ S.B (12*r) := hS.mono hpos (hpos.trans_le hle) hle
  have hB0 := hS.pos r hpos
  have hb : 2*min 1 (σ k₀/2)*S.B r ≤ σ k*S.B (12*r) := by
    have e1 : 2*min 1 (σ k₀/2) ≤ σ k := by
      linarith [min_le_right 1 (σ k₀/2),hmin k hk]
    exact mul_le_mul e1 hB hB0.le (hσ k).le
  obtain ⟨A,hA,hfail,hloc,hbound,-⟩ := hr k hk hk1 (u-6*r) y m ends
  have hl3 : l/12*(12*r) = l*r := by ring
  rw [hl3] at hfail
  refine ⟨A,hA,fun X hX q hq => (hfail X hX q).mpr ?_,fun q X Y hX hY hXY => ?_,hbound⟩
  · refine fail_sub hk2 hk3 ?_ hb ?_ hq
    · exact mul_le_mul_of_nonneg_right (by linarith) hW2.le
    · calc ω/12*S.W (12*r) ≤ ω/12*(12*S.W r) := by gcongr
        _ = ω*S.W r := by ring
  · exact hloc q X Y hX hY fun t ht z hz => hXY t ht z (window_mono hk2 hz)

end TetrominoDeposition.Exchange
