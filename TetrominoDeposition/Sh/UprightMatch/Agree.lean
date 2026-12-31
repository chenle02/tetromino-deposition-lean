/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchAgree.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.AgreeTarget
import TetrominoDeposition.Exchange.WindowsBest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System CuttingPlanarity

variable {s t : System} {J : Bool} {o : ZeroOption} {p : History} {c v : ℝ}

/-- The normalized cost of a run is the least cost of its class and its slack. -/
lemma run_cost (h : s.Runs o J p c) :
    (cost v p) - c = classCost s v J + ((Windows.best s J) - (c+(pay p))) := by
  rw [cost_at h.1.2.1 h.1.2.2,classCost]
  ring

/-- A run has the layer before x, for the times x of its system. -/
lemma runs_on (h : s.Runs o J p c) {x : ℝ} (h1 : -s.cut.1 ≤ x) (h2 : x ≤ s.rest) :
    p.On o (before x) :=
  ⟨before_layer _ _,by rw [h.1.2.1]; exact Exchange.Windows.before_iff.mpr h1,by
    rw [h.1.2.2]; exact Exchange.Windows.before_iff.mpr h2⟩

theorem arraysAgree : ArraysAgree := by
  intro S v r D D₀ ξ ξ' w τ R K h ω ζ f Λ R' L s t q c m hr hW hB hh hh' hξ₀ hξ hξ₁ hτ hω hζ hbig
    hsm hf
    hw₁ hw₂ hw₃ hΛ hD₀ hDR hΛR hΛD hL hLτ hs hq hrange ht tc tr reg₁ reg₂ cs ct ct₀ hreb
  have sA := hs.good
  obtain ⟨sc,sr,-⟩ := hs.room
  have hhr : 0 < h*r := mul_pos hh hr
  have hhr' : h*r ≤ r/16 := by nlinarith
  have w0 : 0 < w := by
    by_contra g
    have := mul_nonpos_of_nonpos_of_nonneg (show w/10 ≤ 0 by linarith) hW.le
    linarith
  have hW1 : 1 ≤ S.W r := by nlinarith
  have hwide : w*S.W r ≤ (Λ+f+1)*S.W r := mul_le_mul_of_nonneg_right (by linarith) hW.le
  have hLwide : Λ*S.W r ≤ (Λ+f+1)*S.W r := mul_le_mul_of_nonneg_right (by linarith) hW.le
  have hDR' : D₀*S.W r < R'*S.W r := mul_lt_mul_of_pos_right hDR hW
  have hΛR' : Λ*S.W r < R'*S.W r := mul_lt_mul_of_pos_right hΛR hW
  have hξB : ξ'*S.B r ≤ ξ*S.B r := mul_le_mul_of_nonneg_right hξ hB.le
  have hξB' : ξ*S.B r ≤ S.B r := by nlinarith
  have hζB : ζ*S.B r ≤ ξ*S.B r := mul_le_mul_of_nonneg_right (by linarith) hB.le
  have hsum : (ζ+τ)*S.B r ≤ S.B r := by nlinarith
  have hζ0 : 0 ≤ ζ*S.B r := by positivity
  have hωB : ω*S.B r ≤ ξ*S.B r := mul_le_mul_of_nonneg_right (by linarith) hB.le
  have hτ0 : 0 ≤ τ*S.B r := by positivity
  -- a run of s of small slack with a site near the cut is tame
  have tame {J : Bool} {u : History} {g e x : ℝ} (hu : s.Runs none J u g)
      (he : (Windows.best s J) - e ≤ g + (pay u)) (heB : e ≤ S.B r) (hx : |x| ≤ r)
      (hn : |(u.site (before x):ℝ)| ≤ (Λ+f+1)*S.W r) : Tame s J e (8*r) (D₀*S.W r) u := by
    obtain ⟨x1,x2⟩ := abs_le.mp hx
    exact ⟨g,hu,he,hrange J u g (before x) hu (by linarith)
      (runs_on hu (by linarith) (by linarith)) hx hn⟩
  have tameA {J : Bool} {u : History} {g e : ℝ} (hu : s.Runs none J u g)
      (he : Windows.best s J - e ≤ g + pay u) (heB : e ≤ S.B r)
      (hn : |(u.site (after (h*r)):ℝ)| ≤ (Λ+f+1)*S.W r) :
      Tame s J e (8*r) (D₀*S.W r) u := by
    refine ⟨g,hu,he,hrange J u g (after (h*r)) hu (by linarith) ⟨after_layer _ _,?_,?_⟩ ?_ hn⟩
    · rw [hu.1.2.1]
      exact (Exchange.Windows.before_iff.mpr (by linarith)).trans (before_after _).le
    · rw [hu.1.2.2]
      exact Exchange.Windows.after_before.mpr (by linarith)
    · change |h*r| ≤ r
      rw [abs_of_pos hhr]
      linarith
  -- the reconstruction of a cheap run of t, at the level E = ξ' or ξ
  have back {E x : ℝ} (hζx : ζ ≤ x) (hxE : 2*x < E) (hE : E ≤ ξ)
      {o : ZeroOption} (ho : o = none ∨ o ∈ sixOptions) {J : Bool} {p : History} {g : ℝ}
      (hp : t.Runs o J p g) (hV : (cost v p) - g ≤ m J + x*S.B r) :
      ∃ u, Tame s J (E*S.B r) (8*r) (D₀*S.W r) u ∧
        (∀ a ∈ Icc (before (-(7/16*r))) (before (-(h*r))), u.site a = p.site a) ∧
        (∀ a ∈ Icc (before (r/8)) (before (7/16*r)), u.site a = p.site a) ∧
        |(p.site (before (-(h*r))):ℝ) - u.site (before 0)| ≤ f*S.W r ∧
        |(p.site (after (h*r)):ℝ) - u.site (before 0)| ≤ f*S.W r ∧
        ∀ a, IsLayer o a → before (-(7/16*r)) ≤ a → a ≤ before (7/16*r) →
          |(p.site a:ℝ)| ≤ Λ*S.W r := by
    have hEB : E*S.B r ≤ S.B r := (mul_le_mul_of_nonneg_right hE hB.le).trans hξB'
    have hxB : x*S.B r ≤ S.B r := mul_le_of_le_one_left hB.le (by linarith)
    obtain ⟨i,g',y,u,hy,hu,he,hl,u1,u2,n1,n2,hΛ'⟩ := hreb o ho J p g hp (by linarith)
    have hl' : (y + (if i = J then 0 else ξ) - x)*S.B r ≤ (cost v p) - g - m J := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hB.le) hl
      linarith
    obtain ⟨rfl,hy'⟩ := right_class hB hy hl' (by linarith) hE hxE
    have hyB := mul_le_mul_of_nonneg_right hy'.le hB.le
    have l1 := Exchange.Windows.before_iff.mpr (show -(7/16*r) ≤ -(h*r) by linarith)
    have l2 := Exchange.Windows.before_iff.mpr (show -(h*r) ≤ 7/16*r by linarith)
    have hn : |(u.site (before (-(h*r))):ℝ)| ≤ (Λ+f+1)*S.W r := by
      rw [u1 _ ⟨l1,le_rfl⟩]
      exact (hΛ' _ (before_layer _ _) l1 l2).trans hLwide
    have hx : |-(h*r)| ≤ r := by rw [abs_neg,abs_of_pos hhr]; linarith
    exact ⟨u,tame hu (by linarith) hEB hx hn,
      u1,u2,n1,n2,hΛ'⟩
  -- the best values of t
  have upper (J : Bool) : classCost t v J ≤ m J + ζ*S.B r := by
    obtain ⟨g,h1,-⟩ := ct₀ J 0 (by
      change |((0:ℤ):ℝ)-0| ≤ 0*S.W r
      simp)
    obtain ⟨x₀,y,u,z,ho,hu,hz,hM⟩ := h1
    obtain ⟨hg,hc⟩ := glue (cutting t.axis) hu hz v
    have hr' : t.Runs none J (u.join z) g :=
      Exchange.Windows.runs_iff.mpr ⟨hg.1,by rw [hg.2.1]; exact ho⟩
    have h2 := run_cost (v := v) hr'
    have h3 := runs_best ht hr'
    linarith
  have lower (J : Bool) : m J - ζ*S.B r ≤ classCost t v J := by
    by_contra g
    obtain ⟨p,g',hp,he⟩ := (ht.top J).1
    have h1 := run_cost (v := v) hp
    rw [he,sub_self,add_zero] at h1
    obtain ⟨i,-,y,-,hy,-,-,hl,-⟩ := hreb _ (.inl rfl) J p g' hp (by linarith)
    have : 0 ≤ (y + (if i = J then 0 else ξ))*S.B r := by
      refine mul_nonneg (add_nonneg hy ?_) hB.le
      split_ifs <;> linarith
    rw [sub_mul] at hl
    linarith
  -- the witnesses are tame
  have wit (J : Bool) : Tame s J (ξ'*S.B r) (8*r) (D₀*S.W r) (q J) := by
    have h1 := hq.slack J
    have hτ' : τ*S.B r ≤ ξ'*S.B r := mul_le_mul_of_nonneg_right (by linarith) hB.le
    refine tame (hq.runs J) (by linarith) (by linarith) (x := 0) (by simpa using hr.le) ?_
    exact (hq.cut J).trans (by nlinarith [mul_nonneg (add_nonneg hΛ hf) hW.le])
  -- the arrays, from the paths through the sites
  have site_in {i : ℤ} (hi : i ∈ siteWindow 0 (w*S.W r)) : |(i:ℝ)| ≤ (Λ+f+1)*S.W r := by
    have : |(i:ℝ)-0| ≤ w*S.W r := hi
    rw [sub_zero] at this
    exact this.trans hwide
  have xs : |-(h*r)| ≤ r := by rw [abs_neg,abs_of_pos hhr]; linarith
  have xs' : |h*r| ≤ r := by rw [abs_of_pos hhr]; linarith
  have hωζ : ω*S.B r ≤ (ω+ζ)*S.B r := by linarith
  have is₁ : Inside s (before (-(h*r))) := inside_at (before_layer _ _) (by linarith)
    (by linarith) le_rfl (before_after _).le
  have it₁ : Inside t (before (-(h*r))) := inside_at (before_layer _ _) (by linarith)
    (by linarith) le_rfl (before_after _).le
  have is₂ : Inside s (after (h*r)) := inside_at (after_layer _ _) (by linarith)
    (by linarith) (before_after _).le le_rfl
  have it₂ : Inside t (after (h*r)) := inside_at (after_layer _ _) (by linarith)
    (by linarith) (before_after _).le le_rfl
  have win {i : ℤ} (hi : |(i:ℝ)| ≤ w*S.W r) : i ∈ siteWindow 0 (w*S.W r) := by
    change |(i:ℝ)-0| ≤ _
    rwa [sub_zero]
  have unwin {i : ℤ} (hi : i ∈ siteWindow 0 (w*S.W r)) : |(i:ℝ)| ≤ w*S.W r := by
    have : |(i:ℝ)-0| ≤ w*S.W r := hi
    rwa [sub_zero] at this
  refine ⟨⟨?_,fun J => ?_,?_⟩,fun J => abs_le.mpr ⟨by linarith [lower J],by linarith [upper J]⟩⟩
  · intro o ho J p g hp hl
    have h1 := run_cost (v := v) hp
    obtain ⟨u,u1,-,-,n1,n2,hΛ'⟩ := back (E := ξ') (x := ζ+τ) (by linarith) (by linarith) hξ
      (.inr ho) hp (by linarith [upper J])
    have hz : |((q J).site (before 0):ℝ)| ≤ w/10*S.W r := (hq.cut J).trans hw₁
    refine ⟨unwin (in_window sA hW.le hs.meets u1 (wit J) hz n1 (by linarith)),
      unwin (in_window sA hW.le hs.meets u1 (wit J) hz n2 (by linarith)),fun a ha a1 a2 => ?_⟩
    have := hΛ' a ha
      ((Exchange.Windows.before_iff.mpr (show -(7/16*r) ≤ -(h*r) by linarith)).trans a1)
      (a2.trans (Exchange.Windows.after_before.mpr (show h*r < 7/16*r by linarith)))
    change |(p.site a:ℝ)| < D/2*S.W r
    exact this.trans_lt (mul_lt_mul_of_pos_right (by linarith) hW)
  · have es := fun i hi => (cs J i hi).imp fun _ k => entry_through sA is₁ k.1
    have et := fun i hi => (ct J i hi).imp fun _ k => entry_through ht it₁ k.1
    have ne := fun i hi => (es i hi).choose_spec.1
    suffices key : ∃ x : ℝ, ∀ i ∈ siteWindow 0 (w*S.W r),
        arrival t (before (-(h*r))) J i = arrival s (before (-(h*r))) J i + (x : WithBot ℝ) from
      key.imp fun x hx i hi => ⟨_,sA.entry _ is₁.1 is₁.2.1 is₁.2.2 J i,by
        rw [← hx i (win hi)]
        exact ht.entry _ it₁.1 it₁.2.1 it₁.2.2 J i⟩
    refine entry_agree (V := siteWindow 0 (w*S.W r)) (J := J) (a := -(7/16*r))
      (b := -(h*r)) sA ht hr hs.meets hhr.le (by linarith)
      (by linarith) le_rfl (by linarith) (by linarith) hDR' reg₁ ne
      (fun i hi => (et i hi).choose_spec.1) (fun i hi g p bp => ?_) (fun i hi g p bp => ?_)
    · obtain ⟨P,rP,cP,eP⟩ := (es i hi).choose_spec.2 g p bp
      have h1 := run_cost (v := v) rP
      obtain ⟨-,⟨⟨-,pf,pl⟩,-,pi⟩,-⟩ := bp
      have eP' (d) (hd : d ∈ Icc (before (-(7/16*r))) (before (-(h*r)))) :
          P.site d = p.site d := eP d ⟨by
            rw [pf]; exact (Exchange.Windows.before_iff.mpr (by linarith)).trans hd.1,hd.2⟩
      refine ⟨P,tame rP (by linarith) hξB' xs ?_,eP'⟩
      rw [eP' _ ⟨Exchange.Windows.before_iff.mpr (by linarith),le_rfl⟩,← pl]
      change |(p.finish:ℝ)| ≤ _
      rw [pi]
      exact site_in hi
    · obtain ⟨P,rP,cP,eP⟩ := (et i hi).choose_spec.2 g p bp
      obtain ⟨-,⟨⟨-,pf,pl⟩,-,-⟩,-⟩ := bp
      obtain ⟨u,tu,u1,-,-,-,hΛ'⟩ := back (E := ξ) (x := ω+ζ) (by linarith) (by linarith) le_rfl
        (.inl rfl) rP (by linarith)
      have eP' (d) (hd : d ∈ Icc (before (-(7/16*r))) (before (-(h*r)))) :
          P.site d = p.site d := eP d ⟨by
            rw [pf]; exact (Exchange.Windows.before_iff.mpr (by linarith)).trans hd.1,hd.2⟩
      refine ⟨fun x x1 x2 => ?_,u,tu,fun d hd => (u1 d hd).trans (eP' d hd)⟩
      rw [← eP' _ ⟨Exchange.Windows.before_iff.mpr x1,Exchange.Windows.before_iff.mpr x2.le⟩]
      exact (hΛ' _ (before_layer _ _) (Exchange.Windows.before_iff.mpr x1)
        (Exchange.Windows.before_iff.mpr (by linarith))).trans_lt hΛR'
  · have es := fun i hi => (cs true i hi).imp fun _ k => exit_through sA is₂ k.2
    have et := fun i hi => (ct true i hi).imp fun _ k => exit_through ht it₂ k.2
    have ne := fun i hi => (es i hi).choose_spec.1
    suffices key : ∃ x : ℝ, ∀ i ∈ siteWindow 0 (w*S.W r),
        exit t (after (h*r)) i = exit s (after (h*r)) i + (x : WithBot ℝ) from
      key.imp fun x hx i hi => ⟨_,sA.leave _ is₂.1 is₂.2.1 is₂.2.2 i,by
        rw [← hx i (win hi)]
        exact ht.leave _ it₂.1 it₂.2.1 it₂.2.2 i⟩
    refine exit_agree (V := siteWindow 0 (w*S.W r)) (J := true) (a := r/8)
      (b := 7/16*r) sA ht hr hs.meets hhr.le (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hDR' reg₂ ne
      (fun i hi => (et i hi).choose_spec.1) (fun i hi p bp => ?_) (fun i hi p bp => ?_)
    · obtain ⟨P,rP,cP,eP⟩ := (es i hi).choose_spec.2 p bp
      have h1 := run_cost (v := v) rP
      obtain ⟨⟨pa,pi,-⟩,-⟩ := bp
      have pl := pa.2.2
      have eP' (d) (hd : d ∈ Icc (after (h*r)) (before (7/16*r))) :
          P.site d = p.site d := eP d ⟨hd.1,by
            rw [pl]; exact hd.2.trans (Exchange.Windows.before_iff.mpr (by linarith))⟩
      refine ⟨P,tameA rP (by linarith) hξB' ?_,eP'⟩
      rw [eP' _ ⟨le_rfl,Exchange.Windows.after_before.mpr (by linarith)⟩,← start_site pa,pi]
      exact site_in hi
    · obtain ⟨P,rP,cP,eP⟩ := (et i hi).choose_spec.2 p bp
      obtain ⟨⟨⟨-,pf,pl⟩,-,-⟩,-⟩ := bp
      obtain ⟨u,tu,-,u2,-,-,hΛ'⟩ := back (E := ξ) (x := ω+ζ) (by linarith) (by linarith) le_rfl
        (.inl rfl) rP (by linarith)
      have eP' (d) (hd : d ∈ Icc (after (h*r)) (before (7/16*r))) :
          P.site d = p.site d := eP d ⟨hd.1,by
            rw [pl]; exact hd.2.trans (Exchange.Windows.before_iff.mpr (by linarith))⟩
      refine ⟨fun x x1 x2 => ?_,u,tu,fun d hd => (u2 d hd).trans
        (eP' d ⟨(Exchange.Windows.after_before.mpr (by linarith)).trans hd.1,hd.2⟩)⟩
      rw [← eP' _ ⟨Exchange.Windows.after_before.mpr x1,Exchange.Windows.before_iff.mpr x2.le⟩]
      exact (hΛ' _ (before_layer _ _) (Exchange.Windows.before_iff.mpr (by linarith))
        (Exchange.Windows.before_iff.mpr x2.le)).trans_lt hΛR'

end TetrominoDeposition.Sh.Upright.MatchPort
