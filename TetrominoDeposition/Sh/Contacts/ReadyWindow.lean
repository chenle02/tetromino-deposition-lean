/-
Le Chen. The old field at a contact, a cut on its free winner and a band centred on
that cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.WindowMesh
public import TetrominoDeposition.Sh.Contacts.Earned

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre path)
open AnchorTest (band)

namespace RegularWindow

variable {n : Counts} {s R s₀ u ℓ : Time} {i e : ℤ} {h w b : ℝ} {p : History}

lemma centre (H : RegularWindow n s R i (400*R) h)
    (hn : good n) (hR : h ≤ (R:ℝ)) (hlow : s - R ≤ u) (hut : u ≤ s₀) (ht : s₀ ≤ s)
    (hp : path n (pre s₀) (pre 0) p) (hi : p.start = i) :
    |(p.site (pre u) : ℝ) - i| ≤ 300 * R := by
  have I : pre u ∈ Icc (pre s₀) (pre 0) :=
    ⟨(Anchor.span_pre hut).2.2.1,(Anchor.span_pre (show 0 ≤ u from bot_le)).2.2.1⟩
  obtain ⟨hq,_,hfin,hstart,_⟩ := Anchor.cut_path hp (.inl rfl) I
  let q := p.restrict (pre s₀) (pre u)
  have hm := (Anchor.moves_iff (cs := q.word) (v := Anchor.pay q) (i := i)
    (x := p.site (pre u)) hn hut).mpr
    ⟨q,hq,hstart.trans hi,hfin,rfl,rfl⟩
  obtain ⟨k,hk⟩ := hm.1
  have he : |(p.site (pre u) : ℝ) - i| ≤ (q.word.length : ℝ) := by
    exact_mod_cast (Cell.cell_size hk).1
  have hz : |(i:ℝ) - i| ≤ 400 * R := by rw [sub_self,abs_zero]; positivity
  refine he.trans ((H.2 u s₀ hlow hut ht).2 _ _ k _ (.inr hz) hk |>.trans ?_)
  have hg : (s₀:ℝ) ≤ u + R := by exact_mod_cast ht.trans (tsub_le_iff_right.mp hlow)
  linarith only [hg,hR,NNReal.coe_nonneg R]

lemma old (H : RegularWindow n s R i (400*R) h)
    (hh : 296 ≤ h) (hR : h ≤ (R:ℝ))
    (hlo : s-R ≤ s₀) (ht : s₀ ≤ s) (he : (s:ℝ) - s₀ ≤ h) :
    continuation n s i ≤ continuation n s₀ i + 300*h ∧
    continuation n s (i+1) ≤ continuation n s₀ i + 300*h := by
  have hi : |(i:ℝ) - i| ≤ 400 * R := by rw [sub_self,abs_zero]; positivity
  have hk : |((i+1:ℤ):ℝ) - i| = 1 := by push_cast; rw [add_sub_cancel_left,abs_one]
  have hj : |((i+1:ℤ):ℝ) - i| ≤ 400 * R := by rw [hk]; linarith only [hh,hR]
  have hd := ((H.2 s₀ s hlo ht le_rfl).1 i hi).2
  have hs := (abs_le.mp (H.1 s (hlo.trans ht) le_rfl (i+1) i hj hi)).2
  rw [hk] at hs
  constructor <;> linarith only [hd,hs,he,hh]

lemma nearby (he : |(e:ℝ) - i| ≤ 300 * R) {z : ℤ} (hz : |(z:ℝ) - e| ≤ (R:ℝ)) :
    |(z:ℝ) - i| ≤ 400 * R := by
  exact (abs_sub_le (z:ℝ) e i).trans (by linarith only [he,hz,NNReal.coe_nonneg R])

lemma band_space (H : RegularWindow n s R i (400*R) h) (hR : h ≤ (R:ℝ))
    (hlow : s-R ≤ u) (ht : u+ℓ ≤ s) (hw : w+1 ≤ h) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ y ∈ Ioc u (u+ℓ), ∀ j ∈ band e (w+1), ∀ k ∈ band e (w+1),
      |continuation n y j - continuation n y k| ≤ |(j : ℝ) - k| + h := by
  intro y hy j hj k hk
  have dist : ∀ z ∈ band e (w+1), |(z:ℝ) - i| ≤ 400 * R :=
    fun z hz => nearby he ((show |(z:ℝ) - e| ≤ w+1 from hz).trans (hw.trans hR))
  exact H.1 y (hlow.trans hy.1.le) (hy.2.trans ht) j k (dist j hj) (dist k hk)

lemma local_space (H : RegularWindow n s R i (400*R) h) (hlow : s-R ≤ u) (ht : u ≤ s)
    (hℓ : ℓ ≤ R) (hb : b ≤ 1/2) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ j : ℤ, |(j : ℝ) - e| ≤ b / 10^5 * ℓ →
      continuation n u j ≤ continuation n u e + (|(j : ℝ) - e| + h) := by
  intro j hj
  have hℓ' : (ℓ:ℝ) ≤ R := by exact_mod_cast hℓ
  have hd : |(j:ℝ) - e| ≤ R := hj.trans
    ((mul_le_of_le_one_left (NNReal.coe_nonneg ℓ) (by linarith only [hb])).trans hℓ')
  exact sub_le_iff_le_add'.mp (abs_le.mp (H.1 u hlow ht j e (nearby he hd)
    (by linarith only [he,NNReal.coe_nonneg R]))).2

lemma waiting (H : RegularWindow n s R i (400*R) h) (hR : h ≤ (R:ℝ))
    (hlow : s-R ≤ u) (ht : u+ℓ ≤ s) (hw : w+1 ≤ h) (he : |(e:ℝ) - i| ≤ 300 * R) :
    ∀ y : Time, u ≤ y → y ≤ u+ℓ → ∀ z ∈ band e w,
      continuation n y z ≤ continuation n u z + 147 * ((ℓ : ℝ) + h) := by
  intro y hy hy' z hz
  have hd : |(z:ℝ) - e| ≤ R := (show |(z:ℝ) - e| ≤ w from hz).trans
    (by linarith only [hw,hR])
  have hr := ((H.2 u y hlow hy (hy'.trans ht)).1 z (nearby he hd)).2
  have hy'' : (y:ℝ) ≤ u + ℓ := by exact_mod_cast hy'
  linarith only [hr,hy'']

end RegularWindow

end TetrominoDeposition.Sh.Contacts
