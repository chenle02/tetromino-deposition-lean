/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}
variable {m : Marks} {d : ℝ}

/-- A conversion at the level of individual words, before maximization. -/
def Rescale (ρ : ℝ) (b : Bits) (m : Marks) (d : ℝ) : Prop :=
  ∀ n s y w cs x v, moves ρ n b s y w cs x v ↔
    ∃ q : ℤ, Route n m s y w cs x q ∧ v = q / d

lemma Rescale.kernel (hs : Rescale ρ b m d) (hd : 0 < d) (hn : good n) (hst : s ≤ t) :
    best ρ n b s t x y = (passage n m s t x y).map (fun a : ℤ => (a : ℝ) / d) := by
  cases h : passage n m s t x y with
  | bot =>
    rw [WithBot.map_bot,best_bot,← not_nonempty_iff_eq_empty]
    rintro ⟨v,cs,hv⟩
    obtain ⟨q,hq,_⟩ := (hs _ _ _ _ _ _ _).1 hv
    exact (show (weightsAt n m s t x y).Nonempty from ⟨q,cs,hq⟩).ne_empty (passage_bot.mp h)
  | coe q =>
    obtain ⟨⟨cs,hcs⟩,up⟩ := (passage_coe hn hst).mp h
    rw [WithBot.map_coe, best_coe hn hst]
    refine ⟨⟨cs,(hs _ _ _ _ _ _ _).2 ⟨q,hcs,rfl⟩⟩,?_⟩
    rintro v ⟨l,hl⟩
    obtain ⟨k,hk,rfl⟩ := (hs _ _ _ _ _ _ _).1 hl
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (up ⟨l,hk⟩)) hd.le

lemma Rescale.offer_set (hs : Rescale ρ b m d) (hd : 0 < d) (hn : good n)
    (z : ℤ) (W : Window) (side : EndFixed) (u : ℝ) :
    offers ρ n b z W side u =
    (fun a : ℝ => a / d) '' (pay side (d*u) '' choices n m z W side) := by
  have eq (i q : ℤ) : pay side (d*u) (i,q) / d =
      (q : ℝ) / d + u * ((side.start z i : ℝ) - side.finish z i) := by
    rw [pay, add_div]
    congr 1
    rw [mul_assoc,mul_div_cancel_left₀ _ hd.ne']
    cases side <;> simp [EndFixed.start,EndFixed.finish]
  ext a
  constructor
  · rintro ⟨i,v,hv,rfl⟩
    rw [hs.kernel hd hn W.property] at hv
    cases h : passage n m W.val.1 W.val.2 (side.start z i) (side.finish z i) with
    | bot => simp [h] at hv
    | coe q =>
      rw [h,WithBot.map_coe,WithBot.coe_inj] at hv
      exact ⟨_,⟨(i,q),h,rfl⟩,by dsimp only; rw [eq,hv]⟩
  · rintro ⟨_,⟨⟨i,q⟩,hq,rfl⟩,rfl⟩
    refine ⟨i,(q:ℝ)/d,?_,eq i q⟩
    rw [hs.kernel hd hn W.property,show passage n m W.val.1 W.val.2
      (side.start z i) (side.finish z i) = ↑q from hq, WithBot.map_coe]

lemma zero_moves :
    moves 0 n b s y w cs x (q:ℝ) ↔ Route n (marks b) s y w cs x q := by
  have val {k : ℤ} (h : Route n (marks b) s y w cs x k) : (k : ℝ) = reward 0 cs := by
    have hv := route_value h
    simp only [wordValue,Prod.mk.injEq] at hv
    simp [hv.2.2,reward]
  constructor
  · rintro ⟨⟨k,hk⟩,eq⟩
    rwa [show q = k from Int.cast_injective (eq.trans (val hk).symm)]
  · exact fun h => ⟨⟨q,h⟩,val h⟩

lemma zero_scale (b : Bits) : Rescale 0 b (marks b) 1 := by
  intro n s y w cs x v
  constructor
  · rintro ⟨⟨q,hq⟩,rfl⟩
    exact ⟨q,hq,by rw [div_one]; exact ((zero_moves.mpr hq).2).symm⟩
  · rintro ⟨q,hq,rfl⟩
    rw [div_one]
    exact zero_moves.mpr hq

theorem cellRecovery : CellRecovery := by
  refine ⟨?_,fun _ _ _ _ _ _ _ _ => zero_moves,?_⟩
  · funext g j h
    simp [step]
  intro n hn b
  constructor
  · intro s t hst x y
    simpa using (zero_scale b).kernel (by norm_num) hn (x:=x) (y:=y) hst
  · intro z W side u
    rw [score,(zero_scale b).offer_set (by norm_num) hn]
    simp [lineScore]

end TetrominoDeposition.Sh
