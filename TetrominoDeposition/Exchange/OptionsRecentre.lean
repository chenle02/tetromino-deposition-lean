/-
Le Chen. The join of M2 and M6. The path estimates at the rounded cut and the radius r
give those at another centre and the radius 6r. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsRecentreTarget
public import TetrominoDeposition.Exchange.OptionsWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables

variable {X Y : AxisZ} {v s : ℝ} {y i k : ℤ} {a c : Layer} {p : History}

lemma carry_cost : (carry s y p).cost v = p.cost v := by
  rw [History.cost,History.cost,carry_reward,carry_duration]

lemma carry_restrict (a b : Layer) :
    (carry s y p).restrict (moveLayer s a) (moveLayer s b) = carry s y (p.restrict a b) := by
  unfold carry
  rw [movePath_restrict]
  congr 1
  unfold History.restrict
  rw [Interior.shift_site]
  simp only [Interior.shiftPath,List.filter_map]
  rfl

lemma carry_ends (h : SeenFrom s y X Y) (hp : Endpoints X none a c i k p) :
    Endpoints Y none (moveLayer s a) (moveLayer s c) (i+y) (k+y) (carry s y p) := by
  refine ⟨carry_across h hp.1,?_,?_⟩
  · change p.start - -y = _
    rw [hp.2.1,sub_neg_eq_add]
  · change (carry s y p).site (moveLayer s p.last) = _
    rw [carry_site]
    exact congrArg (· + y) hp.2.2

lemma carry_ends_back (h : SeenFrom s y X Y)
    (hp : Endpoints Y none (moveLayer s a) (moveLayer s c) (i+y) (k+y) p) :
    Endpoints X none a c i k (carry (-s) (-y) p) := by
  have := carry_ends h.back hp
  simpa only [moveLayer_neg,add_neg_cancel_right] using this

/-- The least cost does not see the move. -/
lemma leastCost_carry (h : SeenFrom s y X Y) (m : WithTop ℝ) :
    LeastCost (Endpoints Y none (moveLayer s a) (moveLayer s c) (i+y) (k+y)) v m ↔
      LeastCost (Endpoints X none a c i k) v m := by
  constructor
  · rintro (⟨h1,rfl⟩ | ⟨p,hp,rfl,hl⟩)
    · exact .inl ⟨fun ⟨p,hp⟩ => h1 ⟨_,carry_ends h hp⟩,rfl⟩
    · exact .inr ⟨_,carry_ends_back h hp,by rw [carry_cost],fun q hq => by
        have := hl _ (carry_ends h hq)
        rw [carry_cost] at this ⊢
        exact this⟩
  · rintro (⟨h1,rfl⟩ | ⟨p,hp,rfl,hl⟩)
    · exact .inl ⟨fun ⟨p,hp⟩ => h1 ⟨_,carry_ends_back h hp⟩,rfl⟩
    · exact .inr ⟨_,carry_ends h hp,by rw [carry_cost],fun q hq => by
        have := hl _ (carry_ends_back h hq)
        rw [carry_cost] at this ⊢
        exact this⟩

/-- X08, the join: another centre and six times the radius. -/
theorem recentreSupply : RecentreSupply := by
  intro X₀ X₁ v r w b w' b' m k T K K' gap A L L' δ η δ' η' a z hs hr hw hb hδ hδ' hL hL' hww
    hwm hbb hbm hT hz hK' hK hgap hA hB hC
  have hw' : 0 < w' := hw.trans_le hww
  have hb' : 0 < b' := hb.trans_le hbb
  have hm : 1 ≤ m := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h hw]
  have hk : 0 ≤ k := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h hw,abs_nonneg (z:ℝ)]
  -- times and sites of the new range lie in the old one
  have tm {d : Layer} (h : nearTime (2*(6*r)) d) : nearTime (T*r) (moveLayer a d) := by
    change |time d + a| ≤ T*r
    have h : |time d| ≤ 2*(6*r) := h
    linarith [abs_add_le (time d) a]
  have st {i : ℤ} (h : nearSite (K'*w') i) : nearSite (K*w) (i+z) := by
    change |((i+z : ℤ):ℝ)| ≤ K*w
    have h : |(i:ℝ)| ≤ K'*w' := h
    push_cast
    linarith [abs_add_le (i:ℝ) z,mul_le_mul_of_nonneg_left hwm (show 0 ≤ K' by linarith),
      mul_le_mul_of_nonneg_right hK hw.le]
  have hLw := mul_le_mul_of_nonneg_left hww hL
  have hLb := mul_le_mul_of_nonneg_left hbb hL
  have hkw := mul_le_mul_of_nonneg_left hww hk
  have hkb := mul_nonneg hk hb'.le
  have eta (e : ℝ) {x x' : ℝ} (h0 : 0 < x) (h : x ≤ x') : e*x ≤ |e| * x' :=
    (mul_le_mul_of_nonneg_right (le_abs_self e) h0.le).trans
      (mul_le_mul_of_nonneg_left h (abs_nonneg e))
  refine ⟨by linarith,hw'.le,hb'.le,hK',L',L+k,L',δ/6,|η|,δ'/(6*m),|η'|,le_rfl,by linarith,
    by linarith,?_,?_⟩
  · intro p hp h1 h2 h3
    have hq : (carry a z p).Valid X₀ none := (carry_across hs ⟨hp,rfl,rfl⟩).1
    have h3' : nearSite (K*w) (carry a z p).start ∨ nearSite (K*w) (carry a z p).finish := by
      refine h3.imp (fun h => ?_) fun h => ?_
      · rw [show (carry a z p).start = p.start + z from sub_neg_eq_add _ _]
        exact st h
      · rw [show (carry a z p).finish = p.finish + z from carry_site p p.last]
        exact st h
    obtain ⟨h4,h5,h6⟩ := hB _ hq (tm h1) (tm h2) h3'
    rw [carry_cost] at h4 h5 h6
    rw [carry_duration] at h5
    refine ⟨by linarith,fun hd => ?_,fun hc => ?_⟩
    · have := h5 (by linarith)
      linarith [eta η hb hbb]
    · obtain ⟨h7,h8⟩ := h6 (by
        linarith [mul_le_mul_of_nonneg_left hbm hL',mul_le_mul_of_nonneg_right hA hb.le])
      refine ⟨fun d hd ht => ?_,fun d e hd he hde h9 h10 => ?_⟩
      · have h11 := h7 _ (carry_on hd) (tm ht)
        rw [carry_site] at h11
        have h11 : |((p.site d + z : ℤ):ℝ)| ≤ L*w := h11
        push_cast at h11
        change |(p.site d:ℝ)| ≤ (L+k)*w'
        have h12 := abs_sub ((p.site d:ℝ)+z) z
        rw [add_sub_cancel_right] at h12
        linarith
      · obtain ⟨h11,h12⟩ := h8 _ _ (carry_on hd) (carry_on he) (moveLayer_le.mpr hde)
          (tm h9) (tm h10)
        rw [carry_restrict,carry_cost] at h11
        refine ⟨by linarith,fun hl => ?_⟩
        have h13 := h12 (by
          change (time e + a) - (time d + a) ≤ δ*r
          linarith)
        rw [carry_site,carry_site] at h13
        push_cast at h13
        rw [add_sub_add_right_eq_sub] at h13
        exact h13.trans (eta η hw hww)
  · have sep {c d : Layer} {i j : ℤ} (h : Separated none (6*r) w' 2 K' (1/2) c d i j) :
        Separated none r w T K gap (moveLayer a c) (moveLayer a d) (i+z) (j+z) := by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
      refine ⟨moveLayer_isLayer h1,moveLayer_isLayer h2,tm h3,tm h4,?_,st h6,st h7⟩
      change gap*r ≤ (time d + a) - (time c + a)
      linarith [mul_le_mul_of_nonneg_right hgap hr.le]
    intro c d i j h
    obtain ⟨⟨M,hM,hMl⟩,h2⟩ := hC _ _ _ _ (sep h)
    refine ⟨⟨M,(leastCost_carry hs _).mp hM,hMl.trans (mul_le_mul_of_nonneg_left hbb hL')⟩,?_⟩
    intro _ c' d' i' j' h' _ t1 t2 s1 s2 M₁ M₂ hM₁ hM₂
    have hm0 : 0 < m := by linarith
    have er : δ'/(6*m)*(6*r) ≤ δ'*r := by
      rw [show δ'/(6*m)*(6*r) = δ'*r/m by field_simp]
      exact div_le_self (by positivity) hm
    have ew : δ'/(6*m)*w' ≤ δ'*w := by
      calc δ'/(6*m)*w' ≤ δ'/(6*m)*(m*w) := mul_le_mul_of_nonneg_left hwm (by positivity)
        _ = δ'*w/6 := by field_simp
        _ ≤ δ'*w := div_le_self (by positivity) (by norm_num)
    have site (i i' : ℤ) : (((i+z : ℤ):ℝ) - ((i'+z : ℤ):ℝ)) = i - i' := by push_cast; ring
    have tim (c c' : Layer) : time (moveLayer a c) - time (moveLayer a c') = time c - time c' :=
      add_sub_add_right_eq_sub _ _ _
    exact (h2 (.inl rfl) _ _ _ _ (sep h') (.inl rfl) (by rw [tim]; exact t1.trans er)
      (by rw [tim]; exact t2.trans er) (by rw [site]; exact s1.trans ew)
      (by rw [site]; exact s2.trans ew) M₁ M₂ ((leastCost_carry hs _).mpr hM₁)
      ((leastCost_carry hs _).mpr hM₂)).trans (eta η' hb hbb)

/-- X08, the window at the cut itself. -/
theorem wideWindowSupply : WideWindowSupply := by
  intro X X₀ v N r W B T K Λ δ η M u h y l hs _ _ h0 huN hrN hB hN hl hj hP j p hp hv c hc ht
  exact long_window hs h0 huN hrN hB hN hl hj hP hp hv hc ht

end TetrominoDeposition.Exchange
