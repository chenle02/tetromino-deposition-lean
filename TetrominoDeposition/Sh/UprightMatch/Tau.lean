/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchTau.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Middle
public import TetrominoDeposition.Sh.UprightMatch.Outer
public import TetrominoDeposition.Exchange.OptionsMiddle
public import TetrominoDeposition.Shells.PassageAgreement.Window
public import TetrominoDeposition.Shells.Variables.Passive
public import TetrominoDeposition.Shells.Interior.CylSlice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X Y : AxisZ} {o : ZeroOption} {p : History}

/-- The central part p of a path in the field X, with or without the option, is replaced by
an ordinary path of the field Y from the site i at -1/2 to the site j at 1/2. The new
path agrees with p on [-7/16,-h] and on [1/8,7/16], stays near the site of p at -h across
the hole, and costs at most 7 η B more. The motion of p is bounded by δ W in times d ρ,
where δ is the tolerance of the connections in Y. -/
theorem middle_tests (hX : Cutting X) (hY : Cutting Y) (hp : p.Valid X o)
    {v ρ W B K A L L' R C d δ η h : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ δ) (hW : 0 ≤ W)
    (h0 : 0 < h) (h1 : h ≤ 1/16) (hd : 2*h ≤ d)
    (hf : p.first ≤ before (-(ρ/2))) (hl : before (ρ/2) ≤ p.last)
    (tf : -(ρ/2) - time p.first ≤ d*ρ) (tl : time p.last - ρ/2 ≤ d*ρ) (hd1 : d ≤ 1)
    (hs : ∀ a, p.On o a → |(p.site a:ℝ)| ≤ K*W)
    (hm : Swaps.Controlled p o v (8*ρ) R C (d*ρ) (δ*W))
    (hb : Swaps.BoundedPaths X o v ρ W B 8 K A L d η)
    (hC : Swaps.Connections Y none v ρ W B 8 K (1/16) L' δ η)
    (hr : Swaps.Returns Y none v ρ W B K h η)
    (s₁ : SeesSame X Y p (before (-(ρ/2))) (before (-(h*ρ))))
    (s₂ : SeesSame X Y p (before (h*ρ)) (before (ρ/2))) {i j : ℤ}
    (hi : |(i:ℝ)| ≤ K*W) (hj : |(j:ℝ)| ≤ K*W)
    (ni : |(p.site (before (-(ρ/2))):ℝ) - i| ≤ δ*W)
    (nj : |(p.site (before (ρ/2)):ℝ) - j| ≤ δ*W) :
    ∃ t, Endpoints Y none (before (-(ρ/2))) (before (ρ/2)) i j t ∧
      (∀ a ∈ Icc (before (-(7/16*ρ))) (before (-(h*ρ))), t.site a = p.site a) ∧
      (∀ a ∈ Icc (before (ρ/8)) (before (7/16*ρ)), t.site a = p.site a) ∧
      (∀ a ∈ Icc (before (-(h*ρ))) (before (h*ρ)), IsLayer none a →
        t.site a ∈ siteWindow (p.site (before (-(h*ρ)))) (η*W)) ∧
      (cost v t) ≤ (cost v p) + 7*(η*B) := by
  have hh : h*ρ ≤ 1/16*ρ := mul_le_mul_of_nonneg_right h1 hρ.le
  have hh0 : 0 < h*ρ := mul_pos h0 hρ
  have hdd : 2*h*ρ ≤ d*ρ := mul_le_mul_of_nonneg_right hd hρ.le
  have hdρ : d*ρ ≤ ρ := by nlinarith
  have on {t : ℝ} (g1 : -(ρ/2) ≤ t) (g2 : t ≤ ρ/2) : p.On o (before t) :=
    ⟨before_layer o t,hf.trans (Interior.cyl_before g1),(Interior.cyl_before g2).trans hl⟩
  have le {x y : ℝ} (h : x ≤ y) : before x ≤ before y := Interior.cyl_before h
  have near {t : ℝ} (g1 : -(ρ/2) ≤ t) (g2 : t ≤ ρ/2) : nearTime (8*ρ) (before t) :=
    abs_le.mpr ⟨show -(8*ρ) ≤ t by linarith,show t ≤ 8*ρ by linarith⟩
  have o₀ := on (t := -(ρ/2)) le_rfl (by linarith)
  have o₁ := on (t := -(7/16*ρ)) (by linarith) (by linarith)
  have o₂ := on (t := -(h*ρ)) (by linarith) (by linarith)
  have o₃ := on (t := h*ρ) (by linarith) (by linarith)
  have o₄ := on (t := ρ/8) (by linarith) (by linarith)
  have o₅ := on (t := 7/16*ρ) (by linarith) (by linarith)
  have o₆ := on (t := ρ/2) (by linarith) le_rfl
  have n₀ := near (t := -(ρ/2)) le_rfl (by linarith)
  have n₂ := near (t := -(h*ρ)) (by linarith) (by linarith)
  have n₃ := near (t := h*ρ) (by linarith) (by linarith)
  have n₆ := near (t := ρ/2) (by linarith) le_rfl
  have tz : 0 ≤ δ*ρ := mul_nonneg hη hρ.le
  have tw : 0 ≤ δ*W := mul_nonneg hη hW
  have same {c : ℝ} (h : 0 ≤ c) (x : ℝ) : |x-x| ≤ c := by rwa [sub_self,abs_zero]
  have left {a b : Layer} (oa : p.On o a) (ob : p.On o b) (hab : a ≤ b)
      (hb : b ≤ before (-(h*ρ))) : (p.restrict a b).Across X none a b :=
    outer_ordinary (cut_endpoints hX hp oa ob hab).1 (.inl (hb.trans (le (by linarith))))
  have right {a b : Layer} (oa : p.On o a) (ob : p.On o b) (hab : a ≤ b)
      (ha : before (h*ρ) ≤ a) : (p.restrict a b).Across X none a b :=
    outer_ordinary (cut_endpoints hX hp oa ob hab).1
      (.inr ((PassageAgreement.after_le_before.mpr hh0).trans ha))
  have sub {a b c e : Layer} (hs : SeesSame X Y p a b) (h1 : a ≤ c) (h2 : e ≤ b) :
      SeesSame X Y p c e := fun t k1 k2 => hs t (h1.trans k1) (k2.trans h2)
  have mv := hm.2 _ _ o₂ o₃ (le (by linarith)) n₂ n₃
  have mv := mv.2 (show h*ρ - -(h*ρ) ≤ d*ρ by linarith)
  have p₁ := portion_none hX hp o₀ o₁ (le (by linarith))
    (left o₀ o₁ (le (by linarith)) (le (by linarith))) (sub s₁ le_rfl (le (by linarith)))
  have p₂ := portion_none hX hp o₃ o₄ (le (by linarith))
    (right o₃ o₄ (le (by linarith)) le_rfl) (sub s₂ le_rfl (le (by linarith)))
  have p₃ := portion_none hX hp o₅ o₆ (le (by linarith))
    (right o₅ o₆ (le (by linarith)) (le (by linarith))) (sub s₂ (le (by linarith)) le_rfl)
  have sep {x y : ℝ} (g1 : -(ρ/2) ≤ x) (g2 : y ≤ ρ/2) (g3 : 1/16*ρ ≤ y-x) {i j : ℤ}
      (hi : |(i:ℝ)| ≤ K*W) (hj : |(j:ℝ)| ≤ K*W) :
      Separated none ρ W 8 K (1/16) (before x) (before y) i j :=
    ⟨before_layer _ _,before_layer _ _,near g1 (by linarith),near (by linarith) g2,g3,hi,hj⟩
  obtain ⟨r₁,e₁,c₁⟩ := connect_near hC
    (sep (x := -(ρ/2)) (y := -(7/16*ρ)) le_rfl (by linarith) (by linarith) (hs _ o₀) (hs _ o₁))
    (sep (x := -(ρ/2)) (y := -(7/16*ρ)) le_rfl (by linarith) (by linarith) hi (hs _ o₁))
    (same tz _) (same tz _) ni (same tw _) p₁
  obtain ⟨r₂,e₂,c₂⟩ := connect_near hC
    (sep (x := h*ρ) (y := ρ/8) (by linarith) (by linarith) (by linarith) (hs _ o₃) (hs _ o₄))
    (sep (x := h*ρ) (y := ρ/8) (by linarith) (by linarith) (by linarith) (hs _ o₂) (hs _ o₄))
    (same tz _) (same tz _) mv (same tw _) p₂
  obtain ⟨r₃,e₃,c₃⟩ := connect_near hC
    (sep (x := 7/16*ρ) (y := ρ/2) (by linarith) le_rfl (by linarith) (hs _ o₅) (hs _ o₆))
    (sep (x := 7/16*ρ) (y := ρ/2) (by linarith) le_rfl (by linarith) (hs _ o₅) hj)
    (same tz _) (same tz _) (same tw _) nj p₃
  obtain ⟨w,ew,cw,hw⟩ := hr _ (hs _ o₂) _ _ (before_layer none _) (before_layer none _)
    (show time (before (-(h*ρ))) = -(h*ρ) from rfl) (show time (before (h*ρ)) = h*ρ from rfl)
  have cd := short_low hX hb hp o₂ o₃ (le (by linarith)) n₂ n₃ (.inl (hs _ o₂))
    (show h*ρ - -(h*ρ) ≤ d*ρ by linarith)
  have tf0 : time p.first ≤ -(ρ/2) := Prod.Lex.monotone_fst _ _ hf
  have tl0 : ρ/2 ≤ time p.last := Prod.Lex.monotone_fst _ _ hl
  have cf := short_low hX hb hp (on_first hp) o₀ hf
    (abs_le.mpr ⟨by linarith,by linarith⟩) n₀ (.inr (hs _ o₀)) tf
  have cl := short_low hX hb hp o₆ (on_last hp) hl n₆
    (abs_le.mpr ⟨by linarith,by linarith⟩) (.inl (hs _ o₆)) tl
  obtain ⟨t,ht,a1,a2,a3,ct⟩ := new_middle hX hY hp o₀ o₁ o₂ o₃ o₄ o₅ o₆ (le (by linarith))
    (le (by linarith)) (le (by linarith)) (le (by linarith)) (le (by linarith))
    (le (by linarith)) (left o₁ o₂ (le (by linarith)) le_rfl)
    (right o₄ o₅ (le (by linarith)) (le (by linarith)))
    (sub s₁ (le (by linarith)) le_rfl) (sub s₂ (le (by linarith)) (le (by linarith)))
    e₁ ew e₂ e₃ c₁ ((le_abs_self _).trans cw) cd c₂ c₃ cf cl
  refine ⟨t,ht,a1,a2,fun a ha hla => ?_,ct⟩
  rw [a3 a ha]
  exact hw a ⟨hla,by rw [ew.1.2.1]; exact ha.1,by rw [ew.1.2.2]; exact ha.2⟩

end TetrominoDeposition.Sh.Upright.MatchPort
