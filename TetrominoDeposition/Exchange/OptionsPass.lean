/-
Le Chen. The join J5a: at a regular radius the count sees the two witnesses at the cut
after new clocks in the cylinder. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPassTarget
import TetrominoDeposition.Exchange.OptionsOld
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Exchange.OptionsRecentre

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (Scales LongPaths)

/-- The outer pieces of a whole path have its sites. -/
lemma outer_sites {X : AxisZ} (hx : Cutting X) {N r : ℝ} {z : Centre} (hr : Room N r z)
    {p : History} (hp : whole N X p) :
    (∀ c, (pre p (entrance r z)).On none c →
      p.On none c ∧ (pre p (entrance r z)).site c = p.site c) ∧
    ∀ c, (post p (exitLayer r z)).On none c →
      p.On none c ∧ (post p (exitLayer r z)).site c = p.site c := by
  have hin := hr.inside hp
  have i1 : IsLayer none (entrance r z) := .inl rfl
  have i2 : IsLayer none (exitLayer r z) := .inr (.inl rfl)
  refine ⟨fun c hc => ?_,fun c hc => ?_⟩
  · have hh := (hx.1 p none hp.1 _ _ hp.1.1 i1
      ⟨le_rfl,hin.1,hin.2.1.trans hin.2.2⟩).2 c hc.2
    exact ⟨⟨hc.1,hc.2.1,hc.2.2.trans (hin.2.1.trans hin.2.2)⟩,hh⟩
  · have hh := (hx.1 p none hp.1 _ _ i2 hp.1.2.1
      ⟨hin.1.trans hin.2.1,hin.2.2,le_rfl⟩).2 c hc.2
    exact ⟨⟨hc.1,(hin.1.trans hin.2.1).trans hc.2.1,hc.2.2⟩,hh⟩

theorem evidenceSupply : EvidenceSupply := by
  intro S f v K K₀ C C₁ Λ δ η D N M h r t t₁ x l X Y p hS hr0 hW hK₀ hC hΛ hD hDK hΛK hΛ1 hC1 hh hhB
    hin h1t hx hy hJX hJY hlong hp hrX hrY hquiet u y hag
  have hr : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr0)
  have ht := abs_le.mp (nearest_time S hr t x)
  have hs := abs_le.mp (nearest_site hW t x)
  change -(r/16) ≤ u - t ∧ u - t ≤ r/16 at ht
  change -(S.W r) ≤ (y:ℝ) - x ∧ (y:ℝ) - x ≤ S.W r at hs
  have hW6 : S.W r ≤ S.W (6*r) := width_mono hS hr (by linarith)
  have hB6 : S.B r ≤ S.B (6*r) := hS.mono hr (show 0 < 6*r by linarith) (by linarith)
  have hB : 0 < S.B r := hS.pos r hr
  have hW61 : 1 ≤ S.W (6*r) := hW.trans hW6
  have h1t' := abs_le.mp h1t
  have hlo := hin.low
  have hhi := hin.high
  have room : Room N (6*r) (u-3*r,(y:ℝ)) :=
    ⟨by linarith,by change 0 ≤ u-3*r-8*(6*r); linarith,by change u-3*r+8*(6*r) ≤ N; linarith⟩
  obtain ⟨X₁,hsX,hX⟩ := hJX
  obtain ⟨Y₁,hsY,hY⟩ := hJY
  obtain ⟨X₀,hs0,hl0⟩ := hlong
  have hP (j) : whole N X (p j) := by
    obtain ⟨d,⟨m,s,_,hs,_⟩,_⟩ := hp.near j
    exact hs.1
  -- the window at the cut
  have hon (j) : (p j).On none (before t₁) := by
    refine ⟨.inl rfl,?_,?_⟩
    · rw [(hP j).2.1]
      exact Prod.Lex.toLex_mono ⟨by linarith,le_rfl⟩
    · rw [(hP j).2.2]
      exact Prod.Lex.toLex_mono ⟨by linarith,show (0 : Fin 3) ≤ 2 by decide⟩
  have hwin (j) := wideWindowSupply X X₀ v N r (S.W r) (S.B r) 52 K₀ Λ δ η M t h x l hs0 hr
    (by norm_num) (by linarith) (by linarith) (by linarith) hhB hin.horizon hin.offers hin.single
    hl0 j (p j) (hp.near j) ⟨before t₁,hon j,by
      change |t₁ - t| ≤ _
      linarith,by
      have hk : 1 ≤ K₀*S.W r := by nlinarith
      cases j
      · rw [hp.one]; push_cast; rw [add_sub_cancel_left,abs_one]; exact hk
      · rw [hp.list,sub_self,abs_zero]; linarith⟩
  have hw : ∀ j c, (p j).On none c → time c ∈ Icc (u-3*r-8*(6*r)) (u-3*r+8*(6*r)) →
      (p j).site c ∈ siteWindow (y:ℝ) ((Λ+2)*S.W (6*r)) := by
    intro j c hc h1
    have h2 := abs_le.mp (hwin j c hc
      (abs_le.mpr ⟨by linarith [h1.1],by linarith [h1.2]⟩))
    have h3 : (Λ+1)*S.W r ≤ (Λ+2)*S.W (6*r) := by nlinarith
    change |((p j).site c:ℝ) - y| ≤ (Λ+2)*S.W (6*r)
    exact abs_le.mpr ⟨by linarith [h2.1,hs.2],by linarith [h2.2,hs.1]⟩
  obtain ⟨s,s',hold⟩ := OldWitness.of_paths hx room hX hsX hrX hp.near hw hΛK
    fun c hc h0 hle => hp.apart c hc h0 (hle.trans
      (Prod.Lex.toLex_mono ⟨by change u-3*r-2*(6*r) ≤ t₁; linarith,le_rfl⟩))
  have hloss : 0 ≤ h + C*S.B (6*r) := by nlinarith
  have hF : ∀ i ∈ siteWindow (y:ℝ) (D*S.W r), |(i:ℝ)-y| ≤ D*S.W (6*r) := fun i hi =>
    le_trans hi (by nlinarith)
  have hK : D*S.W (6*r)+1 ≤ K*S.W (6*r) := by nlinarith
  refine ⟨hold.evidence hx hy hag hX hsX hY hsY hC room (by linarith) (by linarith)
    (by linarith) hF hK hloss (fun w => ?_) hrY hΛ1 (by linarith) (by nlinarith),
    _,_,_,_,s,s',⟨hold,hx,hy,hag,⟨X₁,hX,hsX⟩,⟨Y₁,hY,hsY⟩,hC,room,by linarith,by linarith,
      by linarith,hF,hK,hloss,hrY⟩,fun j c => ⟨(outer_sites hx room (hP j)).1 c,
        (outer_sites hx room (hP j)).2 c⟩⟩
  have e : u-3*r-2*(6*r) = u-15*r := by ring
  rw [e]
  exact hquiet w

end TetrominoDeposition.Exchange
