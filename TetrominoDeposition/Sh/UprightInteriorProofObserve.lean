/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Read the integer
numerator, the paid scores and the complete wide event. Adapted from Shells,
Diameter.ReadSite, SeeScore, SeeMaximum, WideProbe and SeeWide.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

/-- The integer numerator stays visible even at a random probe. -/
structure ObservedBar (Y : Ω → AxisZ) (p : Ω → History) : Prop extends Diameter.Observed Y p where
  raw : Measurable (fun x => (p x).barNum)

lemma ObservedBar.paid {p : Ω → History} (hp : ObservedBar Y p) :
    Measurable (fun x => (p x).barPay) :=
  (measurable_of_countable (fun r : ℤ => (r:ℝ)/4)).comp hp.raw

lemma read_num (a b : Layer) (i : Script) :
    Measurable (fun X => (readHistory a b i X).barNum) := by
  simp only [History.barNum, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    readDecision, Bar.actionReward]
  exact measurable_const

lemma seePath (hY : Measurable Y) {c d : Layer} {E : Ω → History → Prop}
    (h : ∀ p, ObservedBar Y p → Visible Y (fun x => E x (p x))) :
    Visible Y (fun x => ∃ p : History, p.Across (Y x) none c d ∧ E x p) := by
  have H : Visible Y (fun x => ∃ i, Y x ∈ readSet c d i ∧ E x (readHistory c d i (Y x))) := by
    refine Visible.ex fun i => Visible.and (Visible.of_meas ((readSet_meas c d i).preimage hY))
      (h _ ⟨⟨(read_start c d i).comp hY,(read_finish c d i).comp hY,
        (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp ((read_reward c d i).comp hY),
        fun u hu => (read_site c d i hu).comp hY⟩,(read_num c d i).comp hY⟩)
  refine H.congr fun x hx => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hx hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨i,hi,he⟩

lemma seeScore (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p s, ObservedBar Y p → Measurable s → Visible Y (fun x => E x (p x) (s x))) :
    Visible Y (fun x => ∃ p s, Scores (slab a T (Y x)) (l.price (r x)) p s ∧ E x p s) := by
  have H : Visible Y (fun x => ∃ p : History,
      p.Across (Y x) none (before a) (after (a+T)) ∧
        ∃ i, l.admits i p.start p.finish ∧ E x p (r x i + p.barPay)) := by
    refine seePath hY fun p hp => Visible.ex fun i =>
      (Visible.admits i hp.start hp.finish).and (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.paid
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,scores_iff.mpr ⟨hp,i,hi,rfl⟩,he⟩
  · rintro ⟨p,s,hp,he⟩
    obtain ⟨h',i,hi,rfl⟩ := scores_iff.mp hp
    exact ⟨p,h',i,hi,he⟩

lemma seeMaximum (hY : Measurable Y) (hr : Measurable r) {E : Ω → ℝ → Prop}
    (h : ∀ s, Measurable s → Visible Y (fun x => E x (s x))) :
    Visible Y (fun x => ∃ s : ℝ, Maximum (slab a T (Y x)) (l.price (r x)) ↑s ∧ E x s) := by
  have H : Visible Y (fun x => ∃ p s, Scores (slab a T (Y x)) (l.price (r x)) p s ∧
      (¬ ∃ q t, Scores (slab a T (Y x)) (l.price (r x)) q t ∧ s < t) ∧ E x s) := by
    refine seeScore hY hr fun _ s _ hs => Visible.and (Visible.neg ?_) (h s hs)
    exact seeScore hY hr fun _ _ _ ht => Visible.of_meas (measurableSet_lt hs ht)
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hn,he⟩
    exact ⟨s,maximum_iff.mpr ⟨⟨p,hp⟩,fun q t hq =>
      le_of_not_gt fun h' => hn ⟨q,t,hq,h'⟩⟩,he⟩
  · rintro ⟨s,hm,he⟩
    obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp hm
    exact ⟨p,s,hp,fun ⟨q,t,hq,ht⟩ => ht.not_ge (hh _ _ hq),he⟩

variable {c : Layer} {p : History} {X : AxisZ} {f : Price}

lemma contender_slab (h : Contender (slab a T X) f b p) : slab a T X p :=
  let ⟨_,⟨_,_,_,h',_⟩,_⟩ := h
  h'.1

lemma wide_at_iff {r : Fin m → ℝ} :
    WideAt a T b w c l r X ↔
    (IsLayer none c ∧ c ∈ Icc (before a) (after (a+T))) ∧
    ∃ s : ℝ, Maximum (slab a T X) (l.price r) ↑s ∧
      ∃ p u, Scores (slab a T X) (l.price r) p u ∧ s-u ≤ b ∧
      ∃ q v, Scores (slab a T X) (l.price r) q v ∧ s-v ≤ b ∧
        w < |(p.site c : ℝ) - q.site c| := by
  constructor
  · rintro ⟨p,q,hp,hq,hc,_,hw⟩
    obtain ⟨_,⟨s,u,hm,hp,rfl⟩,hu⟩ := hp
    obtain ⟨v,hq,hv⟩ := (contender_at hm).mp hq
    exact ⟨(slab_on hp.1).mp hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
  · rintro ⟨hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
    exact ⟨p,q,(contender_at hm).mpr ⟨u,hp,hu⟩,(contender_at hm).mpr ⟨v,hq,hv⟩,
      (slab_on hp.1).mpr hc,(slab_on hq.1).mpr hc,hw⟩

lemma wide_probe_iff (hX : RegularAxis X) {r : Fin m → ℝ} :
    Wide a T b w l r X ↔
      ∃ j, WideAt a T b w (probe (before a) (after (a+T)) j X) l r X := by
  constructor
  · rintro ⟨c,p,q,hp,hq,hc,_,hw⟩
    have h₁ := contender_slab hp
    have h₂ := contender_slab hq
    have hd := (slab_on h₁).mp hc
    obtain ⟨j,hj,h₃,h₄,he,he'⟩ := probe_pair hX h₁.1 h₂.1 (.inl rfl) hd.2.1 (after (a+T))
    exact ⟨j,p,q,hp,hq,(slab_on h₁).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,
      (slab_on h₂).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,by rwa [he,he']⟩
  · exact fun ⟨_,h⟩ => ⟨_,h⟩

lemma see_wide_at (a T b w : ℝ) {c : AxisZ → Layer} (hc : LayerRead c) (l : Layout m)
    (hY : Measurable Y) (hr : Measurable r) :
    Visible Y (fun x => WideAt a T b w (c (Y x)) l (r x) (Y x)) := by
  simp only [wide_at_iff]
  refine Visible.and (Visible.of_meas ((hc.ordinary.inter
    (hc.inside (before a) (after (a+T)))).preimage hY)) ?_
  refine seeMaximum hY hr fun s hs => seeScore hY hr fun p u hp hu =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hu) measurable_const)) ?_
  refine seeScore hY hr fun q v hq hv =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hv) measurable_const)) ?_
  have hd := measurable_of_countable (fun i : ℤ × ℤ => |(i.1:ℝ) - i.2|)
  exact Visible.of_meas (measurableSet_lt measurable_const
    (hd.comp ((hp.site c hc).prodMk (hq.site c hc))))

lemma wide_joint (a T b w : ℝ) (l : Layout m) : Joint (Wide a T b w l) := by
  apply Visible.joint
  have H : Visible Prod.snd (fun x : (Fin m → ℝ) × AxisZ => ∃ j,
      WideAt a T b w (probe (before a) (after (a+T)) j x.2) l x.1 x.2) :=
    Visible.ex fun j => see_wide_at a T b w (probe_read _ _ j) l measurable_snd measurable_fst
  exact H.congr fun _ hx => (wide_probe_iff hx).symm

end TetrominoDeposition.Shells.Interior.BarIn
