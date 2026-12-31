/-
Le Chen. `Rebuilt` for the changed clocks: a path of large saving is caught in all four
strips, follows the lines of one class there, and gives back a path of the original clocks
near the cut. Book, Chapter 16, L:tt-rebuild with its last display E:tt-reconstruct.
-/
module

public import TetrominoDeposition.Exchange.MatchCaught
public import TetrominoDeposition.Exchange.MatchAgreeTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.Lines

/-- The lines of the four strips: outside those of the original sk, inside those of sl. -/
def drawnLines (S : Scales) (v r κ κ' : ℝ) (sk sl : System) (qk ql : Bool → History)
    (ck cl : Bool → ℝ) (z : Bool → ℝ) (z' : ℝ) : ∀ i : Fin 4, Fin (stripLines i) → Datum
  | 0 => fun j => line₁ S v r κ sk qk ck z (cls j)
  | 1 => fun j => line₂ S v r κ' sl ql cl z (cls j)
  | 2 => fun _ => line₃ S v r κ' ql z'
  | 3 => fun _ => line₄ S v r κ qk z'

/-- Offers depend only on the list and the cut. -/
lemma offered_congr {s t : System} {J : Bool} {i : ℤ} {g : ℝ} (h1 : t.list = s.list)
    (h2 : t.cut = s.cut) (h : Offered t J i g) : Offered s J i g := by
  have key : ∀ l, l = s.list → (∃ k, ((fun J : Bool => match J with
      | true => l
      | false => single l : Bool → Ordered.Offers) J).site k = i + s.cut.2 ∧
        g = ((fun J : Bool => match J with
      | true => l
      | false => single l : Bool → Ordered.Offers) J).offer k) → Offered s J i g := by
    rintro l rfl h
    cases J <;> exact h
  refine key t.list h1 ?_
  rw [← h2]
  cases J <;> exact h

/-- The changed clocks of an assignment have the property `Rebuilt` for the original sl whose
clocks they have near the cut. The class costs are those of the exterior original sk, less the
four savings. -/
theorem changed_rebuilt {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {sk sl t : System}
    {qk ql : Bool → History} {ck cl : Bool → ℝ} {X : AxisZ} {Q M : Set (ℝ × Tag)}
    (hk : Outside S v r D₀ ξ ξ' w τ R K L δ η sk qk ck)
    (hl : Outside S v r D₀ ξ ξ' w τ R K L δ η sl ql cl)
    (hB : 0 < S.B r) (hW : 0 < S.W r)
    -- the changed system: outside sk, at the strips X with the additions Q
    (ht : t.hor = sk.hor ∧ t.list = sk.list ∧ t.cut = sk.cut) (hQf : Q.Finite)
    (hQ : ∀ x z, Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q)
    (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i) (hM : M.Finite) (hQM : Q ⊆ M)
    (hkM : ∀ x z, (x,z) ∉ M → (Launch t.axis x z ↔ Launch sk.axis x z))
    (hX : ∀ x z, r < |x| → (Launch X x z ↔ Launch sk.axis x z)) {h R' : ℝ}
    (hreg : ∀ y (j : ℤ) b, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < R' →
      (Launch X y (j,b) ↔ Launch sl.axis y (j,b)))
    -- the lines
    {κ κ' D e δs H : ℝ} {σ : Fin 4 → ℝ} {N : Fin 4 → Set (ℝ × Tag)} {z : Bool → ℝ} {z' : ℝ}
    (hd : Drawn S v r e H D δs σ N t.axis (drawnLines S v r κ κ' sk sl qk ql ck cl z z'))
    (hN : ∀ i, ∀ q ∈ Q, q.1 ∈ strips r i → q ∈ N i)
    -- the test at the radius of the box, which catches the path
    {K₁ A₁ L₁ δ₁ η₁ c₁ : ℝ} (hbox : ∀ q ∈ M, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| + 2 ≤ K₁*S.W r)
    (hT₁ : ∀ o, BoundedPaths X o v r (S.W r) (S.B r) 8 K₁ A₁ L₁ δ₁ η₁)
    (hT₁' : BoundedPaths sk.axis none v r (S.W r) (S.B r) 8 K₁ A₁ L₁ δ₁ η₁)
    (hC₁ : ∀ o, Connections sk.axis o v r (S.W r) (S.B r) 8 K₁ (1/16) L₁ δ₁ η₁)
    (hKK₁ : K ≤ K₁) (hL₁ : 0 ≤ L₁) (hc₁ : 3*L₁+2*τ ≤ c₁) (hσ : ∀ i, 10*H ≤ σ i)
    (hH : 1+6*c₁+4*(D+e) < H)
    -- the tests of the joins
    {K₀ A₂ L₂ δ₂ η₂ A₀ L₀ δ₀ η₀ A₃ L₃ : ℝ}
    (hT₂ : ∀ o, BoundedPaths X o v r (S.W r) (S.B r) 8 K₀ A₂ L₂ δ₂ η₂)
    (hT₀ : ∀ o, BoundedPaths X o v r (S.W r) (S.B r) 8 K₀ A₀ L₀ δ₀ η₀)
    (hT₃ : ∀ o, BoundedPaths X o v r (S.W r) (S.B r) 8 K A₃ L₃ δ η)
    (hr : Returns sl.axis none v r (S.W r) (S.B r) K h η) {ε d f ζ : ℝ}
    (hA₀ : 1+2*(D+(η+τ))+4*(D+e)+2*L₂ ≤ A₀) (hA₀' : 1+2*D+4*e+4*ε ≤ A₀)
    (hτ : 0 ≤ τ) (he : 0 ≤ e) (hD : 0 ≤ D) (hed : e ≤ d) (heδ : 2*e ≤ δ₀)
    (hDδ : (1+D)*e ≤ δ) (hDK : D+(1+D)*e ≤ K) (hDK₀ : D+(1+D)*e ≤ K₀)
    (hf : 2*((1+D)*e)+η₀ < δs) (hf' : (1+D)*e + η₀ ≤ δ) (h2d : 2*h ≤ d) (hd₀ : d ≤ δ₀)
    (hd₁ : d ≤ δ) (hd' : d ≤ 1) (hh : 0 < h) (hh' : h ≤ 1/16) (hη₀ : 0 ≤ η₀) (hηε : η₀ ≤ ε)
    (hη₁ : 7*η ≤ ε) (hητ : η+τ ≤ ε) (hL₀ : L₀ ≤ K) (hR : L₀*S.W r < R') (hff : η₀+η ≤ f)
    (hζ : 4*e+5*ε ≤ ζ) :
    Rebuilt sl t v r (S.W r) (S.B r) ξ h ζ f L₀
      (fun J => classCost sk v J - (∑ i, σ i)*S.B r) := by
  intro o ho J p g hp hV
  have r0 := hk.pos.1
  have hI := strips_lt r0
  have hY := CuttingPlanarity.cutting t.axis
  obtain ⟨t1,t2,t3⟩ := ht
  have hrest : t.rest = sk.rest := by simp only [System.rest,t1,t3]
  have hp1 : p.Across t.axis o (before (-sk.cut.1)) (before sk.rest) := by
    rw [← t3,← hrest]; exact hp.1
  have hof : Offered sk J p.start g := by
    have hs := (System.runs_offer.mp hp).2
    exact offered_congr t2 t3 hs
  have hV' : p.cost v - g ≤ classCost sk v J - (∑ j, σ j - 1)*S.B r := by linarith
  have hbest : ∀ J p c, sk.Runs o J p c → c + p.reward ≤ sk.best J + τ*S.B r := by
    intro J p c h
    rcases ho with rfl | ho
    · exact (runs_best hk.orig.good h).trans (le_add_of_nonneg_right (mul_nonneg hτ hB.le))
    · exact hk.orig.options o ho J p c h
  obtain ⟨r1,r2,-⟩ := hk.orig.room
  have qr := hk.wit.runs true
  have on {y : ℝ} (h1 : -(8*r) ≤ y) (h2 : y ≤ 8*r) : (qk true).On none (before y) :=
    run_on qr.1 (by linarith) (by linarith)
  have q1 := on (y := -(3*r)) (by linarith) (by linarith)
  have q2 := on (y := 3*r) (by linarith) (by linarith)
  have hKW := mul_le_mul_of_nonneg_right hKK₁ hW.le
  obtain ⟨t₀,t₁,hP,hu,hc⟩ := caught (c := c₁) (x := τ) hY hp1 hof hQf hQ hM hQM hkM hd r0 hB hin hN
    hbox (hT₁ o) hT₁' (hC₁ o) hbest qr (hk.wit.slack true) q1 q2
    ((hk.wit.range true _ q1 (abs_le.mpr ⟨show -(8*r) ≤ -(3*r) by linarith,
      show -(3*r) ≤ 8*r by linarith⟩)).trans hKW)
    ((hk.wit.range true _ q2 (abs_le.mpr ⟨show -(8*r) ≤ 3*r by linarith,
      show 3*r ≤ 8*r by linarith⟩)).trans hKW)
    hL₁ hτ hτ (by linarith) hD he hσ hV' hH
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨i,f₁,f₂,f₃,f₄⟩ := find_lines hk hB hW hY hp1 hof hP hin hQ hX hu hc hV' hN
    (hd.single 0) (hd.single 1) (hd.single 2) (hd.single 3)
    (hd.allowed 0) (hd.allowed 1) (hd.allowed 2) (hd.allowed 3) (hT₂ o) (hT₀ o) hA₀ hτ he hD hH0
    heδ hDδ hDK hDK₀ hf
  obtain ⟨j,rfl⟩ : ∃ j, cls j = i := by cases i <;> [exact ⟨1,rfl⟩; exact ⟨0,rfl⟩]
  have a1 := (hd.allowed 0).1 j
  have a2 := (hd.allowed 1).1 j
  have a3 := (hd.allowed 2).1 (0 : Fin 1)
  have a4 := (hd.allowed 3).1 (0 : Fin 1)
  have b1 : t₁ 1 < -r+1/2*r := (hP.last 1).2
  have b2 : r/2 < t₀ 2 := (hP.first 2).1
  have b3 : t₁ 3 < r+1*r := (hP.last 3).2
  have b0 : -(2*r) < t₀ 0 := (hP.first 0).1
  have b0' : t₁ 0 < -(2*r)+1*r := (hP.last 0).2
  have b3' : r < t₀ 3 := (hP.first 3).1
  have le0 := hP.le 0
  have le3 := hP.le 3
  have pre := hP.before_all hI hin hQ (Z := sk.axis) fun x hx z => hX x z
    (lt_abs.mpr (.inr (by linarith)))
  have suf := hP.after_all hI hin hQ (Z := sk.axis) fun x hx z => hX x z
    (lt_abs.mpr (.inl (by linarith)))
  have g2 := (abs_le.mp (show |leadAt S v r κ' sl ql cl (cls j) (-(r/2))| ≤ D from a2.2.2.2)).1
  have g3 := (abs_le.mp (show |aft v (S.B r) κ' (ql true) (r/2)| ≤ D from a3.2.2.2)).1
  obtain ⟨u,y,y0,yb,ur,yc,ag1,ag2,n1,n2,rg⟩ := rebuild_lines hk hl hB hW hY
    (CuttingPlanarity.cutting X) hp1 hof hP.le (hP.lt hI) hP.on₀ hP.on₁ f₁ f₂ f₃ f₄
    ⟨a1.1,a1.2.1⟩ a2.2.1 ⟨a3.1,a3.2.1⟩ a4.2.1 b0.le (by linarith) b2 (by linarith) hV' pre suf
    (hP.gap hI hin hQ) (hT₀ o) (hT₃ o) hr hR hreg (by linarith) he hed heδ hDδ hDK hDK₀ hD h2d hd₀
    hd₁ hd' hh hh' hηε hη₁ hητ hL₀ hf'
  have fW : η*S.W r ≤ f*S.W r ∧ (η₀+η)*S.W r ≤ f*S.W r :=
    ⟨mul_le_mul_of_nonneg_right (by linarith) hW.le,mul_le_mul_of_nonneg_right hff hW.le⟩
  have hζB := mul_le_mul_of_nonneg_right hζ hB.le
  exact ⟨cls j,cl (cls j),y,u,y0,ur,yb,by linarith,ag1,ag2,n1.trans fW.1,n2.trans fW.2,
    fun a la h1 h2 => rg a la ((TetrominoDeposition.Shells.PassageAgreement.after_le_before.mpr (by linarith)).trans h1)
      (h2.trans (Interior.cyl_before (by linarith)))⟩

end TetrominoDeposition.Exchange.Match
