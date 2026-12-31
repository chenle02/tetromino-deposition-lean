/-
Le Chen. Square IV.2. Rounding the age and the site. Two time radii and one width cover the
rounding, including the initial integer floor in the age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Ordinary
public import TetrominoDeposition.Sh.AnchorShells.Frequency

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (Scales indices mem_indices radius radius_pos earlier)
open Cell (AxisZ Copies)

variable {S : Scales} {d : Data} {z : Cut} {m : Counts} {a : Layer}
  {g : ℝ → ℝ} {v r ρ K Z D C δ η L W B : ℝ}

lemma mesh_half (x : ℝ) {u : ℝ} (hu : 0 < u) :
    |x - (⌊x/u + 1/2⌋:ℝ)*u| ≤ u/2 := by
  have hu' := mul_le_mul_of_nonneg_right (Int.floor_le (x/u + 1/2)) hu.le
  have hl' := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/u + 1/2)) hu
  rw [add_mul,div_mul_cancel₀ _ hu.ne'] at hu' hl'
  rw [abs_le]
  constructor <;> linarith only [hu',hl']

lemma time_round (S : Scales) (z : Cut) (hr : 1 ≤ r) :
    |z.1 - (centre S z r).1| ≤ 2*r := by
  have hp : 0 < r/8 := by linarith
  have hf : |z.1 - (⌊z.1⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one z.1]
  exact (abs_sub_le _ (⌊z.1⌋:ℝ) _).trans
    ((add_le_add hf (mesh_half (⌊z.1⌋:ℝ) hp)).trans (by linarith only [hr]))

lemma site_round (z : Cut) (hw : 1 ≤ S.W r) :
    |(z.2:ℝ) - (centre S z r).2| ≤ S.W r := by
  have hk : 0 < (⌈S.W r⌉:ℝ) := zero_lt_one.trans_le (hw.trans (Int.le_ceil _))
  unfold centre
  dsimp only
  rw [Int.cast_mul]
  exact (mesh_half (z.2:ℝ) hk).trans (by linarith only [Int.ceil_lt_add_one (S.W r),hw])

lemma mesh_eventually (hs : S.Physical g) {d₁ : ℝ} (hd : 0 < d₁) :
    ∀ᶠ n : ℝ in atTop, ∀ j, n^d₁ ≤ radius j → 1 ≤ radius j ∧ 1 ≤ S.W (radius j) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hs.grow.eventually (eventually_ge_atTop (1:ℝ)))
  filter_upwards [(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (max R 1))]
    with n hn
  intro j hj
  exact ⟨(le_max_right _ _).trans (hn.trans hj),one_le_pow₀
    (hR (radius j) ((le_max_left _ _).trans (hn.trans hj))) (n := 2)⟩

lemma ready_common (h : Ready d z r) (hr : 0 < r) : CommonShell.Ready d z r 6 :=
  ⟨⟨by linarith only [h.1,hr],by linarith only [h.2.1,hr]⟩,
    by linarith only [h.1,h.2.1,hr],h.2.2⟩

lemma window_of_ready {R : ℝ} (h : Ready d z r) (hr : 0 < r)
    (hR : R ≤ 56*r) (ha : band d z.1 R a) : CommonShell.Window d z R a := by
  have hx := abs_le.mp ha.2
  unfold age at hx
  refine ⟨ha,?_,?_⟩
  · apply le_of_lt; apply earlier; rw [pre_time]; linarith only [hx.1,h.1,hr,hR]
  · apply le_of_lt; apply earlier; rw [last_time]; linarith only [hx.2,h.2.1,hr,hR]

lemma rounded_window (h : Ready d z r) (hr : 1 ≤ r)
    (ha : band d (centre S z r).1 (22*r) a) : CommonShell.Window d z (56*r) a := by
  have ht := time_round S z hr
  rw [abs_sub_comm] at ht
  refine window_of_ready h (zero_lt_one.trans_le hr) le_rfl ⟨ha.1,?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add ha.2 ht).trans (by linarith only [hr]))

lemma rounded_site {x : ℤ} (hw : 1 ≤ S.W r)
    (hx : |(x:ℝ) - (centre S z r).2| ≤ D*S.W r+1) :
    |(x:ℝ) - z.2| ≤ (D+2)*S.W r := by
  have ht := site_round z hw
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans ((add_le_add hx ht).trans (by linarith only [hw]))

lemma rounded_short (h : Ready d z r) (hr : 1 ≤ r)
    (hw : 1 ≤ S.W r) (hb : 0 ≤ S.B r)
    (test : CommonShell.Short d m z v (S.W r) (S.B r) r (D+2) C) :
    Short (boxAt d S D z r) m v (C+1) := by
  intro a b x y ha hb' hx hy
  obtain ⟨up,low⟩ := test a b x y (rounded_window h hr ha) (rounded_window h hr hb')
    (rounded_site hw hx) (rounded_site hw hy)
  have hc : C*S.B r ≤ (C+1)*S.B r := by linarith only [hb]
  constructor
  · intro ht
    change 3*r ≤ _ at ht
    obtain ⟨p,hp,hx',hy',hcost,hbound⟩ := up (by linarith only [hr,ht])
    refine ⟨p,hp,hx',hy',hcost.trans hc,?_⟩
    intro c hon
    have he : |(p.site c:ℝ) - z.2| ≤ C*S.W r := hbound c hon
    exact (abs_sub_le _ _ _).trans ((add_le_add he (site_round z hw)).trans_eq (by
      change _ = (C+1)*S.W r; ring))
  · exact fun p hp h1 h2 => (neg_le_neg hc).trans (low p hp h1 h2)

end TetrominoDeposition.Sh.AnchorShell
