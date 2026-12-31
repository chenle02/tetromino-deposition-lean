/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchJoin.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Second
public import TetrominoDeposition.Sh.UprightMatch.Tau
public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System

variable {X Y : AxisZ} {o : ZeroOption} {s : System} {i : Bool} {p π π' : History}
  {t₀ t₁ : Fin 4 → ℝ}

lemma controlled_mono {T R C d d' η : ℝ} {v : ℝ} (h : Swaps.Controlled p o v T R C d' η) (hd : d ≤ d') :
    Swaps.Controlled p o v T R C d η :=
  ⟨h.1,fun a b ha hb hab na nb =>
    ⟨(h.2 a b ha hb hab na nb).1,fun ht => (h.2 a b ha hb hab na nb).2 (ht.trans hd)⟩⟩

lemma bounded_mono {v ρ W B T K A L d d' η : ℝ} (h : Swaps.BoundedPaths X o v ρ W B T K A L d' η)
    (hρ : 0 ≤ ρ) (hd : d ≤ d') : Swaps.BoundedPaths X o v ρ W B T K A L d η :=
  fun p hp h1 h2 h3 => by
    have h4 := h p hp h1 h2 h3
    have h5 := mul_le_mul_of_nonneg_right hd hρ
    exact ⟨h4.1,fun h6 => h4.2.1 (h6.trans h5),fun h6 => controlled_mono (h4.2.2 h6) h5⟩

/-- The reconstruction u in the original system s = l of a path p of the changed clocks Y,
from the witnesses π of the class i and π' of the class A. It has slack y B, coincides with
p on both intervals of E:tt-agree, and is near the sites of p at ±h at the cut. -/
theorem rebuild (hY : Cutting Y) (hX : Cutting X) (hp : p.Valid Y o) (h01 : ∀ j, t₀ j ≤ t₁ j)
    (hlt : ∀ j k, j < k → t₁ j < t₀ k) (h0 : ∀ j, p.On o (before (t₀ j)))
    (h1 : ∀ j, p.On o (after (t₁ j))) (hA : (Able s)) (hc : Cutting s.axis)
    {c c' g m κ κ' pk qk pl ql e ε x v B ρ W h d f R : ℝ} {σ : Fin 4 → ℝ}
    {K₀ A₀ L₀ δ₀ η₀ K₁ A₁ L₁ L₂ δ₁ η₁ : ℝ} (hx : 0 ≤ x) (hB : 0 < B) (hW : 0 ≤ W) (hρ : 0 < ρ)
    (hq : s.Runs none i π c) (hq' : s.Runs none true π' c')
    (qa : π.On none (before (-(ρ/2)))) (qb : π'.On none (before (ρ/2)))
    (hP : (cost v (π.restrict π.first (before (-(ρ/2))))) - c = classCost s v i - κ' + pl*B)
    (hQ : (cost v (π'.restrict (before (ρ/2)) π'.last)) = κ' + ql*B)
    (hV : (cost v p) - g ≤ m - (∑ j, σ j - 1)*B)
    (hu : m - κ + (pk + x - ε)*B ≤ (cost v (p.restrict p.first (before (t₀ 0)))) - g)
    (hw : κ + (qk - ε)*B ≤ (cost v (p.restrict (after (t₁ 3)) p.last)))
    (r₁ : (-σ 0 + -pk - e)*B ≤ (cost v (p.restrict (before (t₀ 0)) (after (t₁ 0)))))
    (r₂ : (-σ 1 + pl - e)*B ≤ (cost v (p.restrict (before (t₀ 1)) (after (t₁ 1)))))
    (r₃ : (-σ 2 + ql - e)*B ≤ (cost v (p.restrict (before (t₀ 2)) (after (t₁ 2)))))
    (r₄ : (-σ 3 + -qk - e)*B ≤ (cost v (p.restrict (before (t₀ 3)) (after (t₁ 3)))))
    (j₁ : -(ε*B) ≤ (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))))
    (j₂ : -(ε*B) ≤ (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3)))))
    (hA₀ : 1 - pl - ql + 4*e + 4*ε ≤ A₀)
    (hT₀ : Swaps.BoundedPaths X o v ρ W B 8 K₀ A₀ L₀ δ₀ η₀)
    (hT₁ : Swaps.BoundedPaths X o v ρ W B 8 K₁ A₁ L₁ δ₁ η₁)
    (hC : Swaps.Connections s.axis none v ρ W B 8 K₁ (1/16) L₂ δ₁ η₁)
    (hr : Swaps.Returns s.axis none v ρ W B K₁ h η₁)
    (hs : SeesSame Y X p (after (t₁ 1)) (before (t₀ 2)))
    (hR : L₀*W < R) (hreg : ∀ y (j : ℤ) b, h*ρ ≤ |y| → |y| ≤ ρ/2 → |(j:ℝ)| < R →
      (Launch X y (j,b) ↔ Launch s.axis y (j,b)))
    (g₁ : t₁ 1 < -(ρ/2)) (g₂ : ρ/2 < t₀ 2) (g₁' : -(ρ/2) - t₁ 1 ≤ d*ρ)
    (g₂' : t₀ 2 - ρ/2 ≤ d*ρ) (hd : 2*h ≤ d) (hd₀ : d ≤ δ₀) (hd₁ : d ≤ δ₁) (hd' : d ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1/16) (hη : 0 ≤ δ₁) (hη₁ : 7*η₁ ≤ ε) (hL : L₀ ≤ K₁)
    (hK : |(p.site (after (t₁ 1)):ℝ)| ≤ K₀*W)
    (si : |(π.site (before (-(ρ/2))):ℝ)| ≤ K₁*W) (sj : |(π'.site (before (ρ/2)):ℝ)| ≤ K₁*W)
    (ni : |(p.site (after (t₁ 1)):ℝ) - π.site (before (-(ρ/2)))| ≤ f*W)
    (nj : |(p.site (before (t₀ 2)):ℝ) - π'.site (before (ρ/2))| ≤ f*W) (hf₀ : 0 ≤ f)
    (hf : f + η₀ ≤ δ₁) :
    ∃ (u : History) (y : ℝ), 0 ≤ y ∧ (Windows.best s i) - (c + (pay u)) = y*B ∧ s.Runs none i u c ∧
      (y + x - (4*e+5*ε))*B ≤ (cost v p) - g - (m - (∑ j, σ j)*B) ∧
      (∀ a ∈ Icc (before (-(7/16*ρ))) (before (-(h*ρ))), u.site a = p.site a) ∧
      (∀ a ∈ Icc (before (ρ/8)) (before (7/16*ρ)), u.site a = p.site a) ∧
      |(p.site (before (-(h*ρ))):ℝ) - u.site (before 0)| ≤ η₁*W ∧
      |(p.site (after (h*ρ)):ℝ) - u.site (before 0)| ≤ (η₀+η₁)*W ∧
      (∀ a, IsLayer o a → after (t₁ 1) ≤ a → a ≤ before (t₀ 2) → |(p.site a:ℝ)| ≤ L₀*W) ∧
      (∀ a ∈ Icc π.first (before (-(ρ/2))), u.site a = π.site a) ∧
      (∀ a ∈ Icc (before (ρ/2)) π'.last, u.site a = π'.site a) ∧
      ∃ t, Endpoints s.axis none (before (-(ρ/2))) (before (ρ/2)) (π.site (before (-(ρ/2))))
        (π'.site (before (ρ/2))) t ∧ (cost v t) ≤ (A₀+7*η₁)*B ∧
        ∀ a ∈ Icc (before (-(ρ/2))) (before (ρ/2)), u.site a = t.site a := by
  have hhρ : 0 < h*ρ := mul_pos hh hρ
  have hhρ' : h*ρ ≤ 1/16*ρ := mul_le_mul_of_nonneg_right hh' hρ.le
  have hdρ : d*ρ ≤ 1*ρ := mul_le_mul_of_nonneg_right hd' hρ.le
  obtain ⟨hq2,hcq,hm,hran⟩ := second_pass hY hp h01 hlt h0 h1 hx hB.le hV hu hw r₁ r₂ r₃ r₄ j₁ j₂
    hA₀ hT₀ hs (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) hK
  set q := p.restrict (after (t₁ 1)) (before (t₀ 2)) with hqd
  have hab : after (t₁ 1) ≤ before (t₀ 2) :=
    PassageAgreement.after_le_before.mpr (hlt 1 2 (by decide))
  have qf : q.first = after (t₁ 1) := rfl
  have ql' : q.last = before (t₀ 2) := rfl
  have site {a : Layer} (k1 : after (t₁ 1) ≤ a) (k2 : a ≤ before (t₀ 2)) : q.site a = p.site a :=
    cut_site hY hp (h1 1) (h0 2) ⟨k1,k2⟩
  have lay {z : ℝ} (k1 : t₁ 1 < z) (k2 : z ≤ t₀ 2) :
      after (t₁ 1) ≤ before z ∧ before z ≤ before (t₀ 2) :=
    ⟨PassageAgreement.after_le_before.mpr k1,Exchange.Windows.before_iff.mpr k2⟩
  have on {z : ℝ} (k1 : t₁ 1 < z) (k2 : z ≤ t₀ 2) : q.On o (before z) :=
    ⟨before_layer _ _,(lay k1 k2).1,(lay k1 k2).2⟩
  have near {z : ℝ} (k1 : -(8*ρ) ≤ z) (k2 : z ≤ 8*ρ) : nearTime (8*ρ) (before z) :=
    abs_le.mpr ⟨k1,k2⟩
  have hm' := controlled_mono hm (mul_le_mul_of_nonneg_right hd₀ hρ.le)
  have move {a b : Layer} (ha : q.On o a) (hb : q.On o b) (hl : a ≤ b) (na : nearTime (8*ρ) a)
      (nb : nearTime (8*ρ) b) (ht : time b - time a ≤ d*ρ) :
      |(q.site b:ℝ) - q.site a| ≤ η₀*W := (hm'.2 a b ha hb hl na nb).2 ht
  have sees {a b : ℝ} (k : ∀ y, a ≤ y → y < b → h*ρ ≤ |y| ∧ |y| ≤ ρ/2) (ka : t₁ 1 < a)
      (kb : b ≤ t₀ 2) : SeesSame X s.axis q (before a) (before b) := fun y y1 y2 b' => by
    have z1 := Exchange.Windows.before_iff.mp y1
    have z2 := Exchange.Windows.after_before.mp y2
    obtain ⟨k1,k2⟩ := k y z1 z2
    have k3 := lay (ka.trans_le z1) (z2.le.trans kb)
    refine hreg y _ b' k1 k2 ?_
    rw [site k3.1 k3.2]
    exact (hran _ (before_layer _ _) k3.1 k3.2).trans_lt hR
  have o1 := on (z := -(ρ/2)) g₁ (by linarith)
  have o2 := on (z := ρ/2) (by linarith) g₂.le
  have of : q.On o q.first := on_first hq2.1.1
  have ol : q.On o q.last := on_last hq2.1.1
  have nf : nearTime (8*ρ) q.first := abs_le.mpr
    ⟨show -(8*ρ) ≤ t₁ 1 by linarith,show t₁ 1 ≤ 8*ρ by linarith⟩
  have nl : nearTime (8*ρ) q.last := near (by linarith) (by linarith)
  have hf' := mul_le_mul_of_nonneg_right hf hW
  have hLK := mul_le_mul_of_nonneg_right hL hW
  obtain ⟨t,ht,a1,a2,a3,a4⟩ := middle_tests hX hc hq2.1.1 (K := K₁) (d := d) (δ := δ₁) (η := η₁)
    hρ hη hW hh hh' hd o1.2.1 o2.2.2 g₁' g₂' hd'
    (fun a ha => by
      rw [site ha.2.1 ha.2.2]
      exact (hran a ha.1 ha.2.1 ha.2.2).trans hLK)
    ⟨hm'.1,fun a b ha hb hl na nb => ⟨(hm'.2 a b ha hb hl na nb).1,fun hh =>
      (move ha hb hl na nb hh).trans (mul_le_mul_of_nonneg_right (by linarith) hW)⟩⟩
    (bounded_mono hT₁ hρ.le hd₁) hC hr
    (sees (fun y y1 y2 => by
      rw [abs_of_neg (by linarith)]
      constructor <;> linarith) g₁ (by linarith))
    (sees (fun y y1 y2 => by
      rw [abs_of_pos (by linarith)]
      constructor <;> linarith) (by linarith) g₂.le) si sj
    (by
      have k1 := move of o1 o1.2.1 nf (near (by linarith) (by linarith)) g₁'
      rw [qf,site le_rfl hab] at k1
      have k2 := abs_sub_le (q.site (before (-(ρ/2))):ℝ) (p.site (after (t₁ 1)))
        (π.site (before (-(ρ/2))))
      linarith)
    (by
      have k1 := move o2 ol o2.2.2 (near (by linarith) (by linarith)) nl g₂'
      rw [ql',site hab le_rfl,abs_sub_comm] at k1
      have k2 := abs_sub_le (q.site (before (ρ/2)):ℝ) (p.site (before (t₀ 2)))
        (π'.site (before (ρ/2)))
      linarith)
  obtain ⟨y,y0,y1,y2,y3,y4,y5,y6⟩ := reconstruct hY hp h01 hlt h0 h1 hA hc hB hq hq' qa qb ht hP hQ
    hu hw r₁ r₂ r₃ r₄ j₁ j₂ (a4.trans (by
      have := mul_le_mul_of_nonneg_right hη₁ hB.le
      linarith))
  have bl {a b : ℝ} (k : a ≤ b) : before a ≤ before b := Exchange.Windows.before_iff.mpr k
  have um : (detour π t π' (before (-(ρ/2))) (before (ρ/2))).site (before 0) = t.site (before 0) :=
    y4 _ ⟨bl (by linarith),bl (by linarith)⟩
  have w0 := a3 (before 0) ⟨bl (by linarith),bl hhρ.le⟩ (before_layer _ _)
  change |(t.site (before 0):ℝ) - _| ≤ _ at w0
  have m1 := lay (z := -(h*ρ)) (by linarith) (by linarith)
  have m2 : after (t₁ 1) ≤ after (h*ρ) ∧ after (h*ρ) ≤ before (t₀ 2) :=
    ⟨Interior.cyl_after (by linarith),PassageAgreement.after_le_before.mpr (by linarith)⟩
  rw [site m1.1 m1.2,abs_sub_comm] at w0
  refine ⟨_,y,y0,y1,y2,y6,fun a ha => ?_,fun a ha => ?_,by rw [um]; exact w0,?_,hran,y3,y5,
    t,ht,a4.trans (by linarith),y4⟩
  · rw [y4 a ⟨(bl (by linarith)).trans ha.1,ha.2.trans (bl (by linarith))⟩,a1 a ha]
    exact site ((lay (z := -(7/16*ρ)) (by linarith) (by linarith)).1.trans ha.1) (ha.2.trans m1.2)
  · rw [y4 a ⟨(bl (by linarith)).trans ha.1,ha.2.trans (bl (by linarith))⟩,a2 a ha]
    exact site ((lay (z := ρ/8) (by linarith) (by linarith)).1.trans ha.1)
      (ha.2.trans (lay (z := 7/16*ρ) (by linarith) (by linarith)).2)
  · have k1 := move (on (z := -(h*ρ)) (by linarith) (by linarith))
      ⟨after_layer _ _,m2.1,m2.2⟩ ((bl (by linarith)).trans (before_after _).le)
      (near (by linarith) (by linarith))
      (abs_le.mpr ⟨show -(8*ρ) ≤ h*ρ by linarith,show h*ρ ≤ 8*ρ by linarith⟩) (by
        change h*ρ - -(h*ρ) ≤ d*ρ
        have := mul_le_mul_of_nonneg_right hd hρ.le
        linarith)
    rw [site m1.1 m1.2,site m2.1 m2.2] at k1
    rw [um]
    have k2 := abs_sub_le (p.site (after (h*ρ)):ℝ) (p.site (before (-(h*ρ)))) (t.site (before 0))
    linarith

end TetrominoDeposition.Sh.Upright.MatchPort
