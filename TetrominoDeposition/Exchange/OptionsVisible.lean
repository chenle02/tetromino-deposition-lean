/-
Le Chen. The join J5b: a failure at a larger radius is still a failure of the test there,
after new clocks in a smaller cylinder about the same cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPassTarget
public import TetrominoDeposition.Exchange.OptionsChild
public import TetrominoDeposition.Exchange.OptionsBeside

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (Scales LongPaths)

namespace Visible

lemma moves_mono {a t a' t' δ δ' κ : ℝ} {p : History} (h : Moves a t δ κ p) (ha : a ≤ a')
    (ht : a'+t' ≤ a+t) (hδ : δ' ≤ δ) : Moves a' t' δ' κ p :=
  fun c d hc hd hcd tc td hl => h c d hc hd hcd ⟨ha.trans tc.1,tc.2.trans ht⟩
    ⟨ha.trans td.1,td.2.trans ht⟩ (hl.trans hδ)

lemma stays_mono {a t a' t' y y' w w' : ℝ} {p : History} (h : StaysIn a t y w p) (ha : a ≤ a')
    (ht : a'+t' ≤ a+t) (hw : w + |y-y'| ≤ w') : StaysIn a' t' y' w' p := by
  intro c hc tc
  have h₁ : |(p.site c:ℝ)-y| ≤ w := h c hc ⟨ha.trans tc.1,tc.2.trans ht⟩
  change |(p.site c:ℝ)-y'| ≤ w'
  linarith [abs_sub_le (p.site c:ℝ) y y']

lemma path {X : AxisZ} {N e : ℝ} {b : Rewards} {j : Bool} {p : History}
    (h : Contender (whole N X) (price b j) e p) : whole N X p := by
  obtain ⟨_,⟨_,_,_,⟨hp,_⟩,_⟩,_⟩ := h
  exact hp

lemma slack_mono {X : AxisZ} {N e e' : ℝ} {b : Rewards} {j : Bool} {p : History}
    (h : Contender (whole N X) (price b j) e p) (he : e ≤ e') :
    Contender (whole N X) (price b j) e' p := by
  obtain ⟨d,hd,hde⟩ := h
  exact ⟨d,hd,hde.trans he⟩

end Visible

open Visible

theorem visibleSupply : VisibleSupply := by
  intro S f v K K₀ C C' Λ δ η D D₀ N M h ξ ω w r r' t t₁ x l X Y L R i k s s' hS h0 hW' hD₀ hDK
    hC hη hω hξ hξ1 hD hDD hin ht₁ s₁ s₂ s₃ s₄ s₅ hlong hY u y u' y' hrep hstay j p q e he hp hq
    hps hqs hfail g hg
  have hr' : 0 < r' := zero_lt_one.trans_le (hS.t₀_ge.trans h0)
  have hr : 0 < r := by linarith
  have hW : 1 ≤ S.W r := hW'.trans s₃
  have hB : 0 < S.B r := hS.pos r hr
  have hlow := hin.low
  have hhigh := hin.high
  have a₁ : |u-t| ≤ r/16 := nearest_time S hr t x
  have a₂ : |u'-t| ≤ r'/16 := nearest_time S hr' t x
  have b₁ : |(y:ℝ)-x| ≤ S.W r := nearest_site hW t x
  have b₂ : |(y':ℝ)-x| ≤ S.W r' := nearest_site hW' t x
  have a₃ := abs_le.mp a₁
  have a₄ := abs_le.mp a₂
  have a₅ := abs_le.mp ht₁
  have hbox₁ : u-6*r ≤ u'-6*r' := by linarith [a₃.2,a₄.1]
  have hbox₂ : u'+6*r' ≤ u-6*r+12*r := by linarith [a₃.1,a₄.2]
  have heB : e ≤ S.B r := by nlinarith
  obtain ⟨X₀,hsee,hpaths⟩ := hlong
  -- the modulus of a path which stays near the cut
  have moves {z : History} (hz : Contender (whole N X) (price (rewards l) j) e z)
      (hzs : StaysIn (t₁-8*r) (16*r) x (D₀*S.W r) z) :
      Moves (u-6*r) (12*r) (u'+6*r'-(u'-6*r')) (η*S.W r) z := by
    have ho : z.On none (before t₁) := (whole_on (path hz)).mpr ⟨.inl rfl,by
      change t₁ ∈ Icc 0 N
      constructor <;> linarith [a₅.1,a₅.2]⟩
    have hs : |(z.site (before t₁):ℝ)-x| ≤ D₀*S.W r := hzs _ ho (by
      change t₁ ∈ _
      constructor <;> linarith)
    refine moves_mono (wideMotionSupply X X₀ v N r (S.W r) (S.B r) 52 K₀ Λ δ η M t e x l hsee hr
      (by norm_num) (by linarith) (by linarith) (by linarith) heB hin.horizon hin.offers
      hin.single hpaths j z hz ⟨before t₁,ho,?_,?_⟩) (by linarith [a₃.1]) (by linarith [a₃.2])
      (by linarith)
    · change |t₁-t| ≤ _
      linarith
    · exact hs.trans (mul_le_mul_of_nonneg_right hDK (by linarith))
  have stays {z : History} (hzs : StaysIn (t₁-8*r) (16*r) x (D₀*S.W r) z) :
      StaysIn (u-6*r) (12*r) y ((D-1)*S.W r) z := by
    refine stays_mono hzs (by linarith [a₃.1,a₅.2]) (by linarith [a₃.2,a₅.1]) ?_
    rw [abs_sub_comm]
    nlinarith
  have beside : FailsBeside (u-6*r) (12*r) (u'-6*r') (u'+6*r') (ω*S.W r) (r/100) p q := by
    have key := fun H hH => besideSupply X N (u-6*r) (12*r) (u'-6*r') (u'+6*r') (r/16) H
      (ω*S.W r) (r/100) (η*S.W r) p q (path hp) (path hq) (by linarith [a₃.1])
      (by linarith [a₃.2]) hbox₁
      (by linarith) hbox₂ (moves hp hps) (moves hq hqs) (by positivity) (by linarith) hH
    rcases hfail with ⟨z,h₁,h₂,h₃⟩ | ⟨h₁,c,h₂,h₃,h₄,h₅⟩
    · exact key _ le_rfl (.inl ⟨z,by linarith [a₃.2,a₅.1],by linarith [a₃.1,a₅.2],h₃⟩)
    · refine key (w*S.W r/10) (by nlinarith) (.inr ⟨c,h₂,h₃,?_,h₅⟩)
      rw [h₄]
      constructor <;> linarith [a₃.1,a₃.2,a₅.1,a₅.2]
  let e' := 2*ξ*S.B r - (2*(h + C*S.B (6*r')) + 5*(C*S.B (6*r')))
  have hee : e ≤ e' := by
    simp only [e']
    linarith
  have hyy : C*S.W (6*r') + |(y':ℝ)-y| ≤ (D-1)*S.W r := by
    have := abs_sub_le (y':ℝ) x y
    rw [abs_sub_comm (x:ℝ)] at this
    nlinarith
  have out := childSupply v N (6*r') (S.W (6*r')) K C' C D (h + C*S.B (6*r')) (S.B (6*r'))
    (u'-3*r') (u'-6*r') (u'+6*r') y' (siteWindow y' (D*S.W r')) X Y (rewards l) L R i k s s'
    hrep hY (u-6*r) (12*r) y (D*S.W r) ((D-1)*S.W r) (ω*S.W r) (r/100) e' j g
    (by linarith [a₃.1]) (by linarith [a₃.2]) hbox₁ hbox₂ (by positivity) (by nlinarith) hyy
    (hstay j).1 (hstay j).2 hg p q (slack_mono hp hee) (slack_mono hq hee) (stays hps)
    (stays hqs) beside
  rwa [show e' + (2*(h + C*S.B (6*r')) + 5*(C*S.B (6*r'))) = 2*ξ*S.B r from
    sub_add_cancel _ _] at out

end TetrominoDeposition.Exchange
