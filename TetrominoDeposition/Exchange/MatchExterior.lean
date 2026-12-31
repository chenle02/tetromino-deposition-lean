/-
Le Chen. The two witnesses of an original system, and the costs of a changed path outside
the four strips. Book, Chapter 16, "Comparison in the first exterior", E:tt-wrong.
-/
module

public import TetrominoDeposition.Exchange.MatchExteriorTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System PriceSample
open Shells.Interior (shiftPath shiftAxis)

variable {s : System} {p q : History} {t : ℝ} {d : Layer}

/-- A whole path of the price family is a path around the cut, moved. -/
lemma past_run (hA : s.Admissible) (hq : q.Across (pastAxis s.counts s.bits) none
    (before (-s.hor)) (before 0)) :
    ∃ p : History, p.Across s.axis none (before (-s.cut.1)) (before s.rest) ∧
      toPast s.cut.2 s.rest p = q := by
  have h : SameLaunches (-s.rest) (before (-s.cut.1)) (before s.rest) s.axis
      (shiftAxis s.cut.2 (pastAxis s.counts s.bits)) := by
    intro t i e ha hc
    rw [Interior.shift_launch,← sub_eq_add_neg]
    exact (hA.reads t i e (Exchange.time_le ha)
      (PassageAgreement.after_le_before.mp hc)).symm
  have h1 := (Interior.shift_across s.cut.2).mpr hq
  have e1 : before (-s.hor) = moveLayer (-s.rest) (before (-s.cut.1)) := by
    rw [moveLayer_before,rest]; congr 1; ring
  have e2 : before (0:ℝ) = moveLayer (-s.rest) (before s.rest) := by
    rw [moveLayer_before]; simp
  rw [e1,e2] at h1
  obtain ⟨p,hp,he⟩ := of_moved h h1
  exact ⟨p,hp,by rw [toPast,← he,Interior.shift_undo]⟩

/-- A run has every plain layer between its ends. -/
lemma run_on (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest))
    (h1 : -s.cut.1 ≤ t) (h2 : t ≤ s.rest) : p.On none (before t) :=
  ⟨.inl rfl,hp.2.1.trans_le (Interior.cyl_before h1),
    (Interior.cyl_before h2).trans_eq hp.2.2.symm⟩

/-- Prefixes apart up to the cut: the runs have different sites before the cut. -/
lemma apart_before (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest)) {X : AxisZ}
    (hp' : (toPast s.cut.2 s.rest p).Across X none (before (-s.hor)) (before 0))
    (hq' : (toPast s.cut.2 s.rest q).Across X none (before (-s.hor)) (before 0))
    (h0 : 0 ≤ s.rest)
    (hap : ((toPast s.cut.2 s.rest p).restrict (before (-s.hor)) (before (-s.rest))).Apart
      ((toPast s.cut.2 s.rest q).restrict (before (-s.hor)) (before (-s.rest))) none)
    (hd : time d < 0) (o1 : p.On none d) : p.site d ≠ q.site d := by
  intro he
  have e1 : before (-s.hor) = moveLayer (-s.rest) (before (-s.cut.1)) := by
    rw [moveLayer_before,rest]; congr 1; ring
  have g1 : before (-s.hor) ≤ moveLayer (-s.rest) d := by
    rw [e1]
    exact moveLayer_le.mpr (hp.2.1.symm.trans_le o1.2.1)
  have g2 : moveLayer (-s.rest) d ≤ before (-s.rest) :=
    Prod.Lex.le_iff.mpr (.inl (show time d + -s.rest < -s.rest by linarith))
  have on (u : History) (hu : u.Across X none (before (-s.hor)) (before 0)) :
      u.On none (before (-s.rest)) :=
    ⟨.inl rfl,hu.2.1.trans_le (g1.trans g2),
      (Interior.cyl_before (by linarith)).trans_eq hu.2.2.symm⟩
  have st (u : History) (hu : u.Across X none (before (-s.hor)) (before 0)) :
      (u.restrict (before (-s.hor)) (before (-s.rest))).site (moveLayer (-s.rest) d) =
        u.site (moveLayer (-s.rest) d) := by
    have h := on_first hu.1
    rw [hu.2.1] at h
    exact cut_site (CuttingPlanarity.cutting X) hu.1 h (on u hu) ⟨g1,g2⟩
  have hl := moveLayer_isLayer (s := -s.rest) o1.1
  exact hap _ ⟨⟨hl,g1,g2⟩,⟨hl,g1,g2⟩,by
    rw [st _ hp',st _ hq',toPast_site,toPast_site,he]⟩

/-- X10 (a). -/
theorem hasWitnesses : HasWitnesses := by
  intro S v r D₀ ξ ξ' w τ R K L δ η s hr hW hB hτ hLK hO hP
  have hA := hO.good
  obtain ⟨r1,r2,r3⟩ := hO.room
  obtain ⟨-,-,-,k,p',q',hp',hq',hk,hj,sp,sq,hap,-,-,-,-,lp,lq⟩ := hO.paths
  obtain ⟨p,hp,rfl⟩ := past_run hA hp'
  obtain ⟨q,hq,rfl⟩ := past_run hA hq'
  have e0 : moveLayer (-s.rest) (before 0) = before (-(s.hor-s.cut.1)) := by
    rw [moveLayer_before,zero_add]; rfl
  rw [← e0,toPast_site] at sp sq
  have sp : p.site (before 0) = 0 := by linarith
  have sq : q.site (before 0) = 1 := by linarith
  rw [toPast_reward] at lp lq
  let u : Bool → History := fun J => cond J p q
  let c : Bool → ℝ := fun J => cond J (s.list.offer k) 0
  have hu (J) : (u J).Across s.axis none (before (-s.cut.1)) (before s.rest) := by
    cases J
    exacts [hq,hp]
  have runs (J) : s.Runs none J (u J) (c J) := by
    refine ⟨hu J,?_⟩
    cases J
    · exact ⟨(toPast_start _ _).symm.trans hj,rfl⟩
    · exact ⟨k,hk.trans (toPast_start _ _),rfl⟩
  have slack (J) : s.best J - τ * S.B r ≤ c J + (u J).reward := by
    cases J
    · change mJVal _ _ _ _ - _ ≤ (0:ℝ) + q.reward
      linarith
    · change mAVal _ _ _ _ - _ ≤ s.list.offer k + p.reward
      linarith
  have cut (J) : |((u J).site (before 0) : ℝ)| ≤ 1 := by
    cases J
    · change |(q.site (before 0) : ℝ)| ≤ 1
      rw [sq]; norm_num
    · change |(p.site (before 0) : ℝ)| ≤ 1
      rw [sp]; norm_num
  have h0 : 0 ≤ s.rest := by linarith
  have ne {d : Layer} (hd : time d < 0) (o1 : p.On none d) : p.site d ≠ q.site d :=
    apart_before hp hp' hq' h0 hap hd o1
  refine ⟨u,c,runs,slack,cut,?_,fun J d hd ht => ?_,sp,sq⟩
  · rintro (_ | _) (_ | _) hij d hd ⟨o1,o2,he⟩
    · exact hij rfl
    · exact ne hd o1 he
    · exact ne hd o2 he.symm
    · exact hij rfl
  · have hB' : τ * S.B r ≤ S.B r := mul_le_of_le_one_left hB hτ
    have h := (long_control hA (runs J) (by linarith [slack J]) (runs J)
      (by linarith [hA.time.2]) r3 hO.sites hP ⟨before 0,run_on (hu J)
        (by linarith) h0,by
          change |(0:ℝ)| ≤ 8*r
          rw [abs_zero]; positivity,by
          change |((u J).site (before 0) : ℝ)| ≤ 1 * S.W r
          rw [one_mul]
          exact (cut J).trans hW⟩).1 d hd ht
    exact h.trans (mul_le_mul_of_nonneg_right hLK (by linarith))

/-- X10 (b), E:tt-wrong. -/
theorem firstExterior : FirstExterior := by
  intro S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p g t i J hY hp ho ht hs tt h3 hn
  obtain ⟨hO,hw,hC,hP,⟨hr,hW,hB,hδ,hδ1⟩,⟨hτ,hξ⟩,hK,hL⟩ := h
  have hA := hO.good
  obtain ⟨r1,r2,r3⟩ := hO.room
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (q J).On none (before x) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) :
      |((q J).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range J _ (on h1 h2 J) (abs_le.mpr ⟨h1,h2⟩)
  have q2 := on (x := -(3/2*r)) (by linarith) (by linarith) i
  have n2 := near (x := -(3/2*r)) (by linarith) (by linarith) i
  have hT : s.Tame J (ξ * S.B r) (8*r) (D₀ * S.W r) (q J) :=
    ⟨c J,hw.runs J,by linarith [hw.slack J,mul_le_mul_of_nonneg_right hτ hB],
      fun d hd h => (hw.range J d hd h).trans (mul_le_mul_of_nonneg_right hK hW)⟩
  have := prefix_wrong hA hY (CuttingPlanarity.cutting s.axis) hp ho ht hs (hw.runs i) hr hW hδ
    hδ1 hC (on (by linarith) (by linarith) i) q2 (near (by linarith) (by linarith) i) n2 h3 tt hn
    hO.meets hT
    (fun _ f hf h he => range_follow hA hr hB hξ hW hL (by linarith [hA.time.2]) r3 hO.sites hP
      (hw.runs i) q2 n2 hf h he)
    (fun hi d hd => hw.apart i J hi d (by linarith [hd.2]))
    (κ := ((q i).restrict (before (-(2*r))) (q i).last).cost v) (P := 0) (Q := 0) (ζ := 0)
    (by linarith) (by linarith)
  rwa [zero_add,add_zero] at this

/-- X10 (c). -/
theorem lastExterior : LastExterior := by
  intro S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p t i hY hp ht hs tt h3 hn
  obtain ⟨hO,hw,hC,-,⟨hr,hW,hB,hδ,hδ1⟩,-,-⟩ := h
  have hA := hO.good
  obtain ⟨r1,r2,r3⟩ := hO.room
  have hc := CuttingPlanarity.cutting s.axis
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : (q i).On none (before x) :=
    run_on (hw.runs i).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) :
      |((q i).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range i _ (on h1 h2) (abs_le.mpr ⟨h1,h2⟩)
  have q2 := on (x := 2*r) (by linarith) (by linarith)
  have h4 := cost_split hc (hw.runs i).1.1 q2 v
  have e : (q i).cost v = v*(s.rest + s.cut.1) - (q i).reward := by
    rw [History.cost,History.duration,(hw.runs i).1.2.1,(hw.runs i).1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  have := suffix_bound hA hY hc hp ht hs (hw.runs i) hr hW hδ hδ1 hC
    (on (by linarith) (by linarith)) q2 (near (by linarith) (by linarith))
    (near (by linarith) (by linarith)) h3 tt hn
    (κ := ((q i).restrict (before (2*r)) (q i).last).cost v) (P := τ) (Q := 0) (ζ := τ)
    (by rw [classCost]; linarith [hw.slack i]) (by linarith)
  linarith

end TetrominoDeposition.Exchange.Match
