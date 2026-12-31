/-
Le Chen. Square V.3. Round a fractional family of paths by a common quantile. Book, Chapters
16 and 20. Adapted from Shells.Interior.PackStrip, PackJoin and PackRound.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Base
public import TetrominoDeposition.Shells.Interior.PackPosts
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.PanelBands.Flow

open Shells
open Cell (AxisZ)
open Shells.Interior (cyl_join cyl_restrict)
open Shells.Interior.Pack (Strip piece Rank Active OnePost lottery key_injective posts_or_single)

variable {X : AxisZ} {a b c : Layer} {v : ℝ}

/-- A step at the cut belongs to the left piece, whether it moves or stays. -/
lemma split_cost (p : History) (hac : a ≤ c) (hcb : c ≤ b) (v : ℝ) :
    Refill.cost v (p.restrict a b) =
      Refill.cost v (p.restrict a c) + Refill.cost v (p.restrict c b) := by
  let f := fun d : Decision => decide (d.post ≤ c)
  have hl : (p.restrict a b).steps.filter f = (p.restrict a c).steps := by
    simp only [History.restrict,List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases h : d.post ≤ c
    · simp [f,h,h.trans hcb]
    · simp [f,h]
  have hr : (p.restrict a b).steps.filter (fun d => !(f d)) = (p.restrict c b).steps := by
    simp only [History.restrict,List.filter_filter]
    apply List.filter_congr
    intro d _
    by_cases h : c < d.post
    · simp [f,h,h.not_ge,hac.trans_lt h]
    · simp [f,h,le_of_not_gt h]
  have he := List.length_eq_length_filter_add (l := (p.restrict a b).steps) f
  rw [hl,hr] at he
  simp only [Refill.cost,Anchor.pay,he,Nat.cast_add]
  dsimp only [History.duration,History.restrict]
  ring

lemma join_cost {q r : History} (he : q.last = r.first) (v : ℝ) :
    Refill.cost v (q.join r) = Refill.cost v q + Refill.cost v r := by
  simp only [Refill.cost,Anchor.pay_join,History.duration,he]
  dsimp only [History.join]
  ring

lemma full_cost {p : History} (hp : p.Across X none a b) (v : ℝ) :
    Refill.cost v (p.restrict a b) = Refill.cost v p := by
  obtain ⟨hp,rfl,rfl⟩ := hp
  have he : (p.restrict p.first p.last).steps = p.steps := by
    apply List.filter_eq_self.mpr
    intro d hd
    obtain ⟨_,hb,u,hu,hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨t,_,_,rfl,ht,_⟩ := Diameter.splice_required.mp hr
    exact decide_eq_true ⟨(hu.trans_lt (Diameter.splice_before_lt_after t)).trans_eq ht.symm,hb⟩
  exact congrArg (fun l : List Decision => v * p.duration - (l.length : ℝ)) he

variable {ι : Type} [Fintype ι] {J : Set ℤ} {p : ι → History} {m : ι → ℝ}

/-- At every mass level the same quantile follows one path throughout the strip.
Its cost, integrated over all levels, equals the original weighted cost. -/
def Round (X : AxisZ) (J : Set ℤ) (m : ι → ℝ) (p : ι → History) (v : ℝ) (a b : Layer) : Prop :=
  ∃ F : ℝ → ℝ, Integrable F ∧
    (∫ t in (0:ℝ)..(∑ i, m i), F t) = (∑ i, m i * Refill.cost v ((p i).restrict a b)) ∧
    ∀ t ∈ Ioc 0 (∑ i, m i), ∃ q : History,
      q.Across X none a b ∧ q.Confined none J ∧ F t = Refill.cost v q ∧
      ∀ c ∈ Icc a b, Rank m (fun i => (p i).site c) t (q.site c)

lemma single (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (ho : OnePost (piece p a b)) : Round X J m p v a b := by
  have hcut (i) := hc.1 (p i) none (hs.valid i) a b hs.first hs.last (hs.span i)
  obtain ⟨F,hf,he,hr⟩ := lottery hm (key_injective (piece p a b))
    (fun i => Refill.cost v (piece p a b i))
  refine ⟨F,hf,he,fun t ht => ?_⟩
  obtain ⟨i,hi,hit⟩ := hr t ht
  refine ⟨piece p a b i,(hcut i).1,
    cyl_restrict hc (hs.valid i) (hs.confined i) hs.first hs.last (hs.span i),hit,?_⟩
  intro c hh
  have heq : (fun j => (p j).site c) = fun j => (piece p a b j).site c :=
    funext fun j => ((hcut j).2 c hh).symm
  rw [heq]
  exact Rank.push hm hi (ho.key_site hx (fun j => (hcut j).1.1) c)

lemma glue (hc : Cutting X) (hm : ∀ i, 0 ≤ m i) (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Round X J m p v a c) (h₂ : Round X J m p v c b) : Round X J m p v a b := by
  obtain ⟨F,hf,he,hleft⟩ := h₁
  obtain ⟨G,hg,hh,hright⟩ := h₂
  refine ⟨fun t => F t + G t,hf.add hg,?_,?_⟩
  · rw [intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable,
      he,hh,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add,split_cost (p i) hac hcb]
  intro t ht
  obtain ⟨q,hq,hqJ,hfq,hqr⟩ := hleft t ht
  obtain ⟨r,hr,hrJ,hgr,hrr⟩ := hright t ht
  have hs : q.finish = r.start := by
    rw [History.finish,hq.2.2,Diameter.splice_start hc hr.1,hr.2.1]
    exact Rank.unique hm (hqr c ⟨hac,le_rfl⟩) (hrr c ⟨le_rfl,hcb⟩)
  refine ⟨q.join r,(Diameter.splice_two hc hq hr hs).1,cyl_join hc hq hr hs hqJ hrJ,?_,?_⟩
  · simp only [hfq,hgr,join_cost (hq.2.2.trans hr.2.1.symm)]
  obtain ⟨hl,hr'⟩ := Selected.joined_sites hc hq hr hs
  intro d hd
  rcases le_total d c with h | h
  · rw [hl d ⟨hd.1,h⟩]
    exact hqr d ⟨hd.1,h⟩
  · rw [hr' d ⟨h,hd.2⟩]
    exact hrr d ⟨h,hd.2⟩

lemma round_aux (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (T : Finset Layer) (hs : Strip X J p a b)
    (hT : ∀ c ∈ Ioc a b, Active p c → c ∈ T) : Round X J m p v a b := by
  induction T using Finset.strongInductionOn generalizing a b with | _ T ih
  rcases posts_or_single p a b with ⟨u,hu,w,hw,hu',hw',huw⟩ | ho
  · obtain ⟨h₁,h₂⟩ := hs.split hu (hs.layer hu')
    refine glue hc hm hu.1.le hu.2 ?_ ?_
    · refine ih _ (Finset.erase_ssubset (hT w hw hw')) h₁ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨(hh.2.trans_lt huw).ne,hT c ⟨hh.1,hh.2.trans hu.2⟩ ha⟩
    · refine ih _ (Finset.erase_ssubset (hT u hu hu')) h₂ ?_
      exact fun c hh ha => Finset.mem_erase.mpr
        ⟨hh.1.ne',hT c ⟨hu.1.trans hh.1,hh.2⟩ ha⟩
  · exact single hs hx hc hm v ho

lemma round (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) : Round X J m p v a b := by
  let T := Finset.univ.biUnion fun i => ((p i).steps.map Decision.post).toFinset
  apply round_aux hx hc hm v T hs
  rintro c _ ⟨i,d,hd,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩

end TetrominoDeposition.Sh.PanelBands.Flow
