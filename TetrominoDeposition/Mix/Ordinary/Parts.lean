/-
Le Chen. L:mix-a44, the parts of one path. A path over the ages from r to f is cut in three at
two ages. A part can be enlarged inside the path, and it can be replaced by a path with the
same ends. Each site of a path cuts it in two. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.Ordinary.Trail
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Ordinary

open Graphical (Time)
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {r f a b c : ℝ}
  {w m m₁ m₂ : Set Time} {x y z i j q q₁ q₂ : ℤ} {V V₁ V₂ : Set ℤ}

lemma physical_real (X : Diagram S) {t : ℝ} (ht : 0 ≤ t) : (X.physical t : ℝ) = t / X.α :=
  Real.coe_toNNReal _ (div_nonneg ht X.pos.le)

lemma physical_le (X : Diagram S) (h : a ≤ b) : X.physical a ≤ X.physical b :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

lemma physical_lt (X : Diagram S) (ha : 0 ≤ a) (h : a < b) : X.physical a < X.physical b := by
  rw [← NNReal.coe_lt_coe, physical_real X ha, physical_real X (ha.trans h.le)]
  exact div_lt_div_of_pos_right h X.pos

/-- Each time between two ages is an age. -/
lemma age_of (X : Diagram S) (ha : 0 ≤ a) (hab : a ≤ b) {u : Time} (h₁ : X.physical a ≤ u)
    (h₂ : u ≤ X.physical b) : ∃ c, a ≤ c ∧ c ≤ b ∧ X.physical c = u := by
  have hα : (0:ℝ) < X.α := X.pos
  rw [← NNReal.coe_le_coe, physical_real X ha, div_le_iff₀ hα] at h₁
  rw [← NNReal.coe_le_coe, physical_real X (ha.trans hab), le_div_iff₀ hα] at h₂
  refine ⟨u * X.α, h₁, h₂, ?_⟩
  rw [← NNReal.coe_inj, physical_real X (ha.trans h₁), mul_div_cancel_right₀ _ hα.ne']

lemma piece_iff (h : Between X r f m) : pieceOn X r m x y q V ω ↔
    ∃ cs, Trail (X.N ω) (Cell.marks (X.B ω)) x m cs y q ∧
      V = Ring.Lift.seen x (Ring.Lift.visits x cs) :=
  segment_iff_trail (fun _ hu => (h.2 hu).1)
    fun _ hu _ hv => h.1 ⟨hv.1, hv.2.trans_le (h.2 hu).2⟩

lemma cost_add (X : Diagram S) (h k : ℝ) (q p : ℤ) :
    pathCost X (h + k) (q + p) = pathCost X h q + pathCost X k p := by
  unfold pathCost
  push_cast
  ring

/-- Cut a path between two ordered parts of its window. -/
lemma piece_cut (h : Between X r f m) (h₁ : Between X c f m₁) (h₂ : Between X r c m₂)
    (e : m = m₂ ∪ m₁) (ho : ∀ v ∈ m₂, ∀ u ∈ m₁, v < u) (hp : pieceOn X r m x y q V ω) :
    ∃ z q₁ q₂ V₁ V₂, pieceOn X c m₁ x z q₁ V₁ ω ∧ pieceOn X r m₂ z y q₂ V₂ ω ∧ q = q₁ + q₂ := by
  obtain ⟨cs, k, -⟩ := (piece_iff h).1 hp
  obtain ⟨z, l, s, q₁, q₂, k₁, k₂, -, hq⟩ := k.cut e ho
  exact ⟨z, q₁, q₂, _, _, (piece_iff h₁).2 ⟨l, k₁, rfl⟩, (piece_iff h₂).2 ⟨s, k₂, rfl⟩, hq⟩

lemma piece_join (h : Between X r f m) (h₁ : Between X c f m₁) (h₂ : Between X r c m₂)
    (e : m = m₂ ∪ m₁) (ho : ∀ v ∈ m₂, ∀ u ∈ m₁, v < u) (k₁ : pieceOn X c m₁ x z q₁ V₁ ω)
    (k₂ : pieceOn X r m₂ z y q₂ V₂ ω) : ∃ V, pieceOn X r m x y (q₁ + q₂) V ω := by
  obtain ⟨l, k₁, -⟩ := (piece_iff h₁).1 k₁
  obtain ⟨s, k₂, -⟩ := (piece_iff h₂).1 k₂
  have k := k₁.join k₂ ho
  rw [← e] at k
  exact ⟨_, (piece_iff h).2 ⟨_, k, rfl⟩⟩

/-- Cut a path at one of its sites. -/
lemma piece_site (hr : 0 ≤ r) (hrf : r ≤ f) (h : Between X r f m) (hp : pieceOn X r m x y q V ω)
    (hz : z ∈ V) : ∃ (c : ℝ) (m₁ m₂ : Set Time) (q₁ q₂ : ℤ) (V₁ V₂ : Set ℤ), r ≤ c ∧ c ≤ f ∧
      Between X c f m₁ ∧ Between X r c m₂ ∧ pieceOn X c m₁ x z q₁ V₁ ω ∧
        pieceOn X r m₂ z y q₂ V₂ ω ∧ q = q₁ + q₂ := by
  obtain ⟨cs, k, rfl⟩ := (piece_iff h).1 hp
  obtain ⟨w₁, w₂, hw, l, s, q₁, q₂, k₁, k₂, hq⟩ := k.at_site hz
  rcases hw with ⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩
  · have b₁ : Between X f f ∅ := ⟨by rw [Ioo_self], empty_subset _⟩
    exact ⟨f, ∅, _, q₁, q₂, _, _, hrf, le_rfl, b₁, h, (piece_iff b₁).2 ⟨l, k₁, rfl⟩,
      (piece_iff h).2 ⟨s, k₂, rfl⟩, hq⟩
  · obtain ⟨c, h₁, h₂, rfl⟩ := age_of X hr hrf (h.2 hu).1 (h.2 hu).2
    have b₁ : Between X c f (m ∩ Ici (X.physical c)) :=
      ⟨fun v hv => ⟨h.1 ⟨(h.2 hu).1.trans_lt hv.1, hv.2⟩, hv.1.le⟩,
        fun v hv => ⟨hv.2, (h.2 hv.1).2⟩⟩
    have b₂ : Between X r c (m ∩ Iio (X.physical c)) :=
      ⟨fun v hv => ⟨h.1 ⟨hv.1, hv.2.trans_le (h.2 hu).2⟩, hv.2⟩,
        fun v hv => ⟨(h.2 hv.1).1, le_of_lt hv.2⟩⟩
    exact ⟨c, _, _, q₁, q₂, _, _, h₁, h₂, b₁, b₂, (piece_iff b₁).2 ⟨l, k₁, rfl⟩,
      (piece_iff b₂).2 ⟨s, k₂, rfl⟩, hq⟩

/-- A path with no duration has at most one launch. -/
lemma piece_instant (h : Between X r r m) (hp : pieceOn X r m x y q V ω) :
    |(x:ℝ) - y| ≤ 1 ∧ -1 ≤ pathCost X 0 q ∧ pathCost X 0 q ≤ 0 := by
  obtain ⟨cs, k, -⟩ := (piece_iff h).1 hp
  obtain ⟨h₁, h₂, h₃⟩ := k.instant (t := X.physical r) (by rw [← Icc_self]; exact h.2)
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hd' : X.d ≤ 1 := Real.sqrt_le_one.2 X.α.2.2
  have h₂' : (0:ℝ) ≤ q := by exact_mod_cast h₂
  have h₃' : (q:ℝ) ≤ 1 := by exact_mod_cast h₃
  refine ⟨by exact_mod_cast h₁, ?_, ?_⟩ <;> unfold pathCost <;> nlinarith [mul_nonneg hd.le h₂']

/-- The part of the window w after the part m, which ends at the age b. -/
def upper (X : Diagram S) (b : ℝ) (w m : Set Time) : Set Time := (w ∩ Ici (X.physical b)) \ m

/-- The part of the window w before the part m, which starts at the age a. -/
def lower (X : Diagram S) (a : ℝ) (w m : Set Time) : Set Time := (w ∩ Iic (X.physical a)) \ m

/-- The part from i to j, with p launches, of a path from x to y with q launches. -/
def Part (X : Diagram S) (ω : S) (r : ℝ) (w : Set Time) (x y q : ℤ) (a b : ℝ) (m : Set Time)
    (i j p : ℤ) : Prop :=
  ∃ (q₁ q₃ : ℤ) (V₁ V₂ V₃ : Set ℤ), pieceOn X b (upper X b w m) x i q₁ V₁ ω ∧
    pieceOn X a m i j p V₂ ω ∧ pieceOn X r (lower X a w m) j y q₃ V₃ ω ∧ q = q₁ + p + q₃

lemma between_upper (h : Between X r f w) (hm : Between X a b m) (hra : r ≤ a) (hab : a ≤ b) :
    Between X b f (upper X b w m) :=
  ⟨fun _ hv => ⟨⟨h.1 ⟨(physical_le X (hra.trans hab)).trans_lt hv.1, hv.2⟩, hv.1.le⟩,
    fun hm' => (hm.2 hm').2.not_gt hv.1⟩, fun _ hv => ⟨hv.1.2, (h.2 hv.1.1).2⟩⟩

lemma between_lower (h : Between X r f w) (hm : Between X a b m) (hab : a ≤ b) (hbf : b ≤ f) :
    Between X r a (lower X a w m) :=
  ⟨fun _ hv => ⟨⟨h.1 ⟨hv.1, hv.2.trans_le (physical_le X (hab.trans hbf))⟩, hv.2.le⟩,
    fun hm' => (hm.2 hm').1.not_gt hv.2⟩, fun _ hv => ⟨(h.2 hv.1.1).1, hv.1.2⟩⟩

section Sets

variable (h : Between X r f w) (hm : Between X a b m) (hmw : m ⊆ w) (ha : 0 ≤ a) (hab : a < b)
include hm hmw

lemma window_split : w = (lower X a w m ∪ m) ∪ upper X b w m := by
  ext v
  simp only [lower, upper, mem_union, mem_sdiff, mem_inter_iff, mem_Iic, mem_Ici]
  constructor
  · intro hv
    by_cases k : v ∈ m
    · exact .inl (.inr k)
    rcases le_or_gt v (X.physical a) with k₁ | k₁
    · exact .inl (.inl ⟨⟨hv, k₁⟩, k⟩)
    · exact .inr ⟨⟨hv, not_lt.1 fun k₂ => k (hm.1 ⟨k₁, k₂⟩)⟩, k⟩
  · rintro ((hv | hv) | hv)
    · exact hv.1.1
    · exact hmw hv
    · exact hv.1.1

omit hmw in
lemma lower_lt : ∀ v ∈ lower X a w m, ∀ u ∈ m, v < u := fun v hv _ hu =>
  ((show v ≤ X.physical a from hv.1.2).trans (hm.2 hu).1).lt_of_ne fun e => hv.2 (e ▸ hu)

omit hmw in
lemma lt_upper : ∀ v ∈ m, ∀ u ∈ upper X b w m, v < u := fun _ hv u hu =>
  ((hm.2 hv).2.trans (show X.physical b ≤ u from hu.1.2)).lt_of_ne fun e => hu.2 (e ▸ hv)

include ha hab
omit hmw in
lemma lower_upper : ∀ v ∈ lower X a w m ∪ m, ∀ u ∈ upper X b w m, v < u := by
  rintro v (hv | hv) u hu
  · exact (show v ≤ X.physical a from hv.1.2).trans_lt ((physical_lt X ha hab).trans_le hu.1.2)
  · exact lt_upper hm v hv u hu

omit hmw in
lemma lower_two : ∀ v ∈ lower X a w m, ∀ u ∈ m ∪ upper X b w m, v < u := by
  rintro v hv u (hu | hu)
  · exact lower_lt hm v hv u hu
  · exact lower_upper hm ha hab v (.inl hv) u hu

include h

omit hmw ha in
lemma between_head (hra : r ≤ a) (hbf : b ≤ f) : Between X r b (lower X a w m ∪ m) := by
  have pa := physical_le X hra
  have pb := physical_le X hab.le
  refine ⟨fun v hv => ?_, ?_⟩
  · by_cases k : v ∈ m
    · exact .inr k
    · refine .inl ⟨⟨h.1 ⟨hv.1, hv.2.trans_le (physical_le X hbf)⟩, ?_⟩, k⟩
      exact not_lt.1 fun k₂ => k (hm.1 ⟨k₂, hv.2⟩)
  · rintro v (hv | hv)
    · exact ⟨(h.2 hv.1.1).1, (show v ≤ _ from hv.1.2).trans pb⟩
    · exact ⟨pa.trans (hm.2 hv).1, (hm.2 hv).2⟩

omit hmw ha in
lemma between_rest (hra : r ≤ a) (hbf : b ≤ f) : Between X a f (m ∪ upper X b w m) := by
  have pa := physical_le X hbf
  have pb := physical_le X hab.le
  refine ⟨fun v hv => ?_, ?_⟩
  · by_cases k : v ∈ m
    · exact .inl k
    · refine .inr ⟨⟨h.1 ⟨(physical_le X hra).trans_lt hv.1, hv.2⟩, ?_⟩, k⟩
      exact not_lt.1 fun k₂ => k (hm.1 ⟨hv.1, k₂⟩)
  · rintro v (hv | hv)
    · exact ⟨(hm.2 hv).1, (hm.2 hv).2.trans pa⟩
    · exact ⟨pb.trans hv.1.2, (h.2 hv.1.1).2⟩

/-- Three paths in a row are one path. -/
lemma piece_three (hra : r ≤ a) (hbf : b ≤ f) {p q₃ : ℤ} {V₃ : Set ℤ}
    (k₁ : pieceOn X b (upper X b w m) x i q₁ V₁ ω) (k₂ : pieceOn X a m i j p V₂ ω)
    (k₃ : pieceOn X r (lower X a w m) j y q₃ V₃ ω) :
    ∃ V, pieceOn X r w x y (q₁ + p + q₃) V ω := by
  obtain ⟨V, k⟩ := piece_join (between_head h hm hab hra hbf) hm (between_lower h hm hab.le hbf)
    rfl (lower_lt hm) k₂ k₃
  obtain ⟨V', k'⟩ := piece_join h (between_upper h hm hra hab.le)
    (between_head h hm hab hra hbf) (window_split hm hmw) (lower_upper hm ha hab) k₁ k
  exact ⟨V', by rwa [add_assoc]⟩

/-- A path has a part in each window. -/
lemma part_exists (hra : r ≤ a) (hbf : b ≤ f) (hp : pieceOn X r w x y q V ω) :
    ∃ i j p, Part X ω r w x y q a b m i j p := by
  have hd := between_head h hm hab hra hbf
  obtain ⟨i, q₁, q', _, _, k₁, k, rfl⟩ := piece_cut h (between_upper h hm hra hab.le) hd
    (window_split hm hmw) (lower_upper hm ha hab) hp
  obtain ⟨j, p, q₃, _, _, k₂, k₃, rfl⟩ := piece_cut hd hm (between_lower h hm hab.le hbf) rfl
    (lower_lt hm) k
  exact ⟨i, j, p, q₁, q₃, _, _, _, k₁, k₂, k₃, (add_assoc _ _ _).symm⟩

/-- Enlarge a part inside its path. The new part consists of the old one and of one path at each of
its ends. -/
lemma part_grow {c d : ℝ} (hrc : r ≤ c) (hca : c ≤ a) (hbd : b ≤ d) (hdf : d ≤ f)
    {p : ℤ} (hp : Part X ω r w x y q a b m i j p) :
    ∃ m' i' j' p', Between X c d m' ∧ m' ⊆ w ∧ Part X ω r w x y q c d m' i' j' p' ∧
      ∃ (n₁ n₂ : Set Time) (p₁ p₂ : ℤ) (U₁ U₂ : Set ℤ), Between X b d n₁ ∧ Between X c a n₂ ∧
        pieceOn X b n₁ i' i p₁ U₁ ω ∧ pieceOn X c n₂ j j' p₂ U₂ ω ∧ p' = p₁ + p + p₂ := by
  obtain ⟨q₁, q₃, V₁, V₂, V₃, k₁, k₂, k₃, rfl⟩ := hp
  let m' := w ∩ Icc (X.physical c) (X.physical d)
  have hm' : Between X c d m' := ⟨fun v hv => ⟨h.1 ⟨(physical_le X hrc).trans_lt hv.1,
    hv.2.trans_le (physical_le X hdf)⟩, hv.1.le, hv.2.le⟩, inter_subset_right⟩
  have sub : m ⊆ m' := fun v hv => ⟨hmw hv, (physical_le X hca).trans (hm.2 hv).1,
    (hm.2 hv).2.trans (physical_le X hbd)⟩
  have hcd : c < d := by linarith
  have bu := between_upper h hm (hrc.trans hca) hab.le
  have bl := between_lower h hm hab.le (hbd.trans hdf)
  -- the upper part of the path is cut at d, the lower one at c
  have e₁ : upper X b w m = upper X b m' m ∪ upper X d w m' := by
    ext v
    simp only [upper, m', mem_union, mem_sdiff, mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨hv, k⟩, hn⟩
      have k' := (physical_le X (hca.trans hab.le)).trans k
      rcases le_or_gt v (X.physical d) with l | l
      · exact .inl ⟨⟨⟨hv, k', l⟩, k⟩, hn⟩
      · exact .inr ⟨⟨hv, l.le⟩, fun g => g.2.2.not_gt l⟩
    · rintro (⟨⟨⟨hv, -⟩, k⟩, hn⟩ | ⟨⟨hv, k⟩, hn⟩)
      · exact ⟨⟨hv, k⟩, hn⟩
      · exact ⟨⟨hv, (physical_le X hbd).trans k⟩, fun g => hn (sub g)⟩
  have e₃ : lower X a w m = lower X c w m' ∪ lower X a m' m := by
    ext v
    simp only [lower, m', mem_union, mem_sdiff, mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨⟨hv, k⟩, hn⟩
      have k' := k.trans (physical_le X (hab.le.trans hbd))
      rcases le_or_gt (X.physical c) v with l | l
      · exact .inr ⟨⟨⟨hv, l, k'⟩, k⟩, hn⟩
      · exact .inl ⟨⟨hv, l.le⟩, fun g => g.2.1.not_gt l⟩
    · rintro (⟨⟨hv, k⟩, hn⟩ | ⟨⟨⟨hv, -⟩, k⟩, hn⟩)
      · exact ⟨⟨hv, k.trans (physical_le X hca)⟩, fun g => hn (sub g)⟩
      · exact ⟨⟨hv, k⟩, hn⟩
  have bn₁ : Between X b d (upper X b m' m) := between_upper hm' hm hca hab.le
  have bn₂ : Between X c a (lower X a m' m) := between_lower hm' hm hab.le hbd
  obtain ⟨i', s₁, p₁, _, _, g₁, g₂, rfl⟩ := piece_cut bu (between_upper h hm' hrc hcd.le) bn₁ e₁
    (fun v hv _ hu => lt_upper hm' v hv.1.1 _ hu) k₁
  obtain ⟨j', p₂, s₂, _, _, g₃, g₄, rfl⟩ := piece_cut bl bn₂ (between_lower h hm' hcd.le hdf) e₃
    (fun v hv u hu => lower_lt hm' v hv u hu.1.1) k₃
  obtain ⟨U, g⟩ := piece_three hm' hm sub ha hab hca hbd g₂ k₂ g₃
  exact ⟨m', i', j', p₁ + p + p₂, hm', inter_subset_left, ⟨s₁, s₂, _, _, _, g₁, g, g₄, by ring⟩,
    _, _, p₁, p₂, _, _, bn₁, bn₂, g₂, g₃, rfl⟩

end Sets

end TetrominoDeposition.Mix.Ordinary
