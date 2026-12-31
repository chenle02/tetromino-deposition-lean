/-
Le Chen. III.1, Chapter 20. Use the interior word with both its launch layers fixed, shift
its ordinary panel and fill only the two remaining intervals by stays.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Middle
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Links
public import TetrominoDeposition.Shells.HistoryJoin.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Crossing.Slab.III1

open Graphical Shells PassageAgreement Set

/-- The strict inequality at the physical output leaves room even for
the after layer there. Equality at the input uses the before layer. -/
lemma place {n : Counts} {m : Cell.Bits} {h : Cell.RecordZ} {Y : Cell.AxisZ} {o v K : ℝ}
    (hn : regular n) (hY : RegularAxis Y)
    (hL : ∀ t : ℝ, t ≠ 0 → ∀ z, Launch (axis n m h) t z ↔ Launch Y (t+o) z)
    {s r : Time} (hs : 0 < s) {c d : Layer} {x y : ℤ}
    (hc : IsLayer none c) (hd : IsLayer none d)
    (htc : time c = o - r) (htd : time d = o - s)
    (hj : RouteJoin n m v s r x y K) : Link Y v c d x y K := by
  obtain ⟨a,b,cs,q,hsa,hab,hbr,hr,hK⟩ := hj
  have ha : 0 < (a:ℝ) := hs.trans_le hsa
  have hab' : (a:ℝ) ≤ b := hab
  have hbr' : (b:ℝ) < r := hbr
  obtain ⟨ds,hvalid,hw,hend,_⟩ := of_route hn h (pre_layer b) (pre_le_pre.mpr hab)
    (show Route n (Cell.marks m) a x (window (pre b) a) cs y q by rwa [window_pre])
  let p := path (pre b) a x ds
  let Δ := (b:ℝ) - a
  have hp : Diameter.panel (-(b:ℝ)) Δ (axis n m h) p := by
    rw [Diameter.panel, show -(b:ℝ)+Δ = -(a:ℝ) by unfold Δ; ring]
    exact ⟨hvalid,rfl,rfl⟩
  have hl : ∀ t ∈ Ico 0 Δ, ∀ z, Launch (axis n m h) (-(b:ℝ)+t) z ↔
      Launch Y (o-b+t) z := by
    intro t ht z
    rw [hL _ (by unfold Δ at ht; linarith [ht.2]), show -(b:ℝ)+t+o = o-b+t by ring]
  obtain ⟨p',hp',hx,hy,hw',_,_⟩ := panelShift _ _ _ _ _ (sub_nonneg.mpr hab') hl _ hp
  have he : o-b+Δ = o-a := by unfold Δ; ring
  rw [Diameter.panel,he] at hp'
  have hlens : p'.steps.length = cs.length := by
    simpa only [History.word,List.length_map] using congrArg List.length (hw'.trans hw)
  have hmid : Link Y v (before (o-b)) (before (o-a)) x y
      (v * ((o-a) - (o-b)) - cs.length) := by
    refine ⟨p',hp',hx,hy.trans hend,?_⟩
    rw [Refill.cost,History.duration,hp'.2.1,hp'.2.2,Anchor.pay,hlens]
    exact le_rfl
  have hleft : c ≤ before (o-b) :=
    Prod.Lex.le_iff.mpr (.inl (show time c < o-b by linarith))
  have hright : before (o-a) ≤ d := by
    have e : o-a ≤ time d := by linarith [show (s:ℝ) ≤ a from hsa]
    rcases e.lt_or_eq with hlt|heq
    · exact Prod.Lex.le_iff.mpr (.inl hlt)
    · exact Prod.Lex.le_iff.mpr (.inr ⟨heq,Fin.zero_le _⟩)
  obtain ⟨l,⟨hlp,hls,hlf⟩,_⟩ :=
    Variables.stay hY hc (.inl rfl) hleft x v
  obtain ⟨w,⟨hwp,hws,hwf⟩,_⟩ :=
    Variables.stay hY (.inl rfl) hd hright y v
  obtain ⟨p₀,hp₀,hs₀,hf₀,hk₀⟩ := link_join
    (link_join ⟨l,hlp,hls,hlf,wait_cost hlp v⟩ hmid) ⟨w,hwp,hws,hwf,wait_cost hwp v⟩
  refine ⟨p₀,hp₀,hs₀,hf₀,hk₀.trans ?_⟩
  rw [htc,htd]
  change v * ((o-b) - (o-r)) + _ + v * ((o-s) - (o-a)) ≤ K
  linarith only [hK]

end TetrominoDeposition.Sh.Crossing.Slab.III1
