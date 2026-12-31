/- Le Chen. B2–B4. Use a single IV.2 origin for every rounded centre, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.OriginShellsTarget
public import TetrominoDeposition.Sh.CutMass.CoverFromShells
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Supply.Origin

variable {S : Scales} {r v Z C H δ K : ℝ} {ix : Index} {m : Counts} {d : Data}

def fixed (ix : Index) : ℝ × ℤ := (ix.1,ix.2)

lemma rounded (ix : Index) (hw : 1 ≤ S.W r) :
    |((centre S r ix).2:ℝ)-ix.2| ≤ 2*S.W r := by
  let l := ⌈S.W r⌉
  have hl : S.W r ≤ (l:ℝ) := Int.le_ceil _
  have h₀ : 0 < (l:ℝ) := zero_lt_one.trans_le (hw.trans hl)
  have h₁ := (le_div_iff₀ h₀).mp (Int.floor_le ((ix.2:ℝ)/l))
  have h₂ := (div_lt_iff₀ h₀).mp (Int.lt_floor_add_one ((ix.2:ℝ)/l))
  have h₃ : (l:ℝ) < S.W r + 1 := Int.ceil_lt_add_one _
  change |((l * ⌊(ix.2:ℝ)/l⌋:ℤ):ℝ)-ix.2| ≤ _
  rw [Int.cast_mul,abs_le]
  constructor <;> nlinarith

lemma within {x y z : ℤ} {A B W : ℝ} (h : |(x:ℝ)-y| ≤ A*W)
    (h' : |(y:ℝ)-z| ≤ B*W) : |(x:ℝ)-z| ≤ (A+B)*W := by
  rw [add_mul]
  exact (abs_sub_le (x:ℝ) y z).trans (add_le_add h h')

lemma window {t : ℝ} (ht : t ∈ Icc 0 (d.T:ℝ)) (e : Bool)
    (h : |t-ix.1| ≤ r) : CommonShell.Window d (fixed ix) r (atLayer d t e) := by
  obtain ⟨hl,hr⟩ := faces d t e
  refine ⟨⟨hr.1,?_⟩,hl.2.2.1,hr.2.2.1⟩
  unfold Refill.age
  rw [Motion.face_time ht,sub_add_cancel]
  exact h

lemma link {a b : Layer} {x y : ℤ} (hw : 1 ≤ S.W r) (hb : 1 ≤ S.B r) (hk : C+2 ≤ K)
    (h : CommonShell.Short d m (fixed ix) v (S.W r) (S.B r) r (Z+8) C)
    (ha : CommonShell.Window d (fixed ix) (56*r) a)
    (hb' : CommonShell.Window d (fixed ix) (56*r) b)
    (hg : r ≤ time b-time a) (hx : |(x:ℝ)-ix.2| ≤ (Z+8)*S.W r)
    (hy : |(y:ℝ)-ix.2| ≤ (Z+8)*S.W r) :
    Connect m v (K*S.W r) (K*S.B r) (centre S r ix).2 a b x y := by
  obtain ⟨p,hp,h₁,h₂,hcost,conf⟩ := (h a b x y ha hb' hx hy).1 hg
  refine ⟨p,hp,h₁,h₂,?_,?_⟩
  · unfold Refill.cost History.duration at hcost
    rw [hp.2.1,hp.2.2] at hcost
    exact hcost.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · intro c hc
    have hi : |(p.site c:ℝ)-ix.2| ≤ C*S.W r := conf c hc
    have hr := rounded ix hw
    rw [abs_sub_comm] at hr
    exact (within hi hr).trans (mul_le_mul_of_nonneg_right hk (by linarith))

lemma bounds (hr : 1 ≤ r) (hw : 1 ≤ S.W r) (hb : 1 ≤ S.B r)
    (hz : 1 ≤ Z) (hk : C+2 ≤ K)
    (ready : CommonShell.Ready d (fixed ix) r H)
    (h : CommonShell.Tests d m (fixed ix) S v r H 1 Z (Z+8) C δ 1) :
    LocalBounds S d m v (Z+2) K r ix := by
  obtain ⟨_,long,short⟩ := h ready
  let z := centre S r ix
  obtain ⟨hu,hu'⟩ := Cover.strip S ix (show 0 < r by linarith)
  change (ix.1:ℝ)-21*r ≤ z.1 at hu
  change z.1+r ≤ (ix.1:ℝ)-19*r at hu'
  intro h₁ h₂
  change 0 ≤ z.1-8*r at h₁
  change z.1+8*r ≤ d.T at h₂
  have in_slab {t : ℝ} (ht : t ∈ Icc (z.1-8*r) (z.1+8*r)) :
      t ∈ Icc 0 (d.T:ℝ) := ⟨h₁.trans ht.1,ht.2.trans h₂⟩
  have win {t : ℝ} (ht : t ∈ Icc (z.1-8*r) (z.1+8*r)) (e : Bool) :
      CommonShell.Window d (fixed ix) (56*r) (atLayer d t e) := by
    apply window (in_slab ht)
    rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have hl : z.1-2*r ∈ Icc (z.1-8*r) (z.1+8*r) := ⟨by linarith,by linarith⟩
  have hh : z.1+2*r ∈ Icc (z.1-8*r) (z.1+8*r) := ⟨by linarith,by linarith⟩
  have tl := Motion.face_time (in_slab hl) false
  have th := Motion.face_time (in_slab hh) false
  have hround := rounded ix hw
  constructor
  · rintro A hA q hq ⟨t,ht,htt,e,he⟩
    obtain ⟨hnear,cost⟩ := long A hA q hq ⟨atLayer d t e,
      window ⟨htt.1.le,htt.2.le⟩ e (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]),
      by rw [one_mul]; exact he⟩
    constructor
    · intro t ht e
      rw [abs_sub_comm] at hround
      exact within (hnear _ (win ht e)) hround
    · have ht' : time (atLayer d (z.1-2*r) false) < time (atLayer d (z.1+2*r) false) :=
        by linarith
      have hc := (cost _ _ (win hl false) (win hh false) (Prod.Lex.le_iff.mpr (.inl ht'))).1
      change |v * (time (atLayer d (z.1+2*r) false) - time (atLayer d (z.1-2*r) false)) -
        pay _| ≤ _ at hc
      rw [show time (atLayer d (z.1+2*r) false) - time (atLayer d (z.1-2*r) false) =
        4*r by linarith,abs_sub_comm] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · intro t ht e k i hk' hi
    have hmid : t ∈ Icc (z.1-8*r) (z.1+8*r) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have tm := Motion.face_time (in_slab hmid) e
    have hkw : |(k:ℝ)-ix.2| ≤ (Z+8)*S.W r :=
      (within hk' hround).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hiw : |(i:ℝ)-ix.2| ≤ (Z+8)*S.W r :=
      (within hi hround).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    exact ⟨link hw hb hk short (win hl false) (win hmid e) (by linarith [ht.1]) hkw hiw,
      link hw hb hk short (win hmid e) (win hh false) (by linarith [ht.2]) hiw hkw⟩

end Supply.Origin

end TetrominoDeposition.Sh.Cuts.Parts
