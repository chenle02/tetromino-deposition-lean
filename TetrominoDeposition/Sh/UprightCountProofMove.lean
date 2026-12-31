/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. The chosen centre forces a common launch
and the remaining centres retain evidence. Adapted from
Shells.Count.{Early,OtherBridge,OtherMiddle,OtherProof,LateUses,LateProof,Move}. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofRise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room entrance exitLayer window_start window_stop)
open Shells.Count (Visit whole_on)

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma quiet_prefix (hy : Cutting Y) (hs : ∀ i, ¬ Launch Y t i)
    (hw : whole N Y w) (ha : w.On none a) (ht : time a ≤ t) :
    w.On none (min a (before t)) ∧ w.site (min a (before t)) = w.site a := by
  rcases Selected.layer_dichotomy t ha.1 with hl|hl
  · rw [min_eq_left hl]
    exact ⟨ha,rfl⟩
  have he := le_antisymm (window_stop ht) hl
  subst a
  have hf := (splice_before_lt_after t).le
  rw [min_eq_right hf]
  have hd : w.On none (before t) := (whole_on hw).mpr ⟨.inl rfl,((whole_on hw).mp ha).2⟩
  obtain ⟨h,h₁,h₂⟩ := splice_restrict hy hw.1 hd.1 ha.1 ⟨hd.2.1,hf,ha.2.2⟩
  exact ⟨hd,h₁.symm.trans ((quiet_payment hs h).1.symm.trans h₂)⟩

lemma keeps_early {p w : Bool → History}
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hp : ∀ j, whole N X (p j)) (hw : ∀ j, whole N Y (w j))
    (hs : ∀ j, Keeps r z (p j) (w j))
    (he : Early (z.1-2*r) (p false) (p true)) :
    Early (z.1-2*r) (w false) (w true) := by
  rintro a ht ⟨ha,ha',heq⟩
  obtain ⟨hl,hl'⟩ := quiet_prefix g.cutNew (g.silent hr.pos) (hw false) ha ht
  obtain ⟨hu,hu'⟩ := quiet_prefix g.cutNew (g.silent hr.pos) (hw true) ha' ht
  obtain ⟨hd,hd'⟩ := (hs false).prefix (hp false) (hw false) hl (min_le_right _ _)
  obtain ⟨hk,hk'⟩ := (hs true).prefix (hp true) (hw true) hu (min_le_right _ _)
  exact he _ ((Interior.time_mono (min_le_left _ _)).trans ht)
    ⟨hd,hk,hd'.symm.trans (hl'.trans (heq.trans (hu'.symm.trans hk')))⟩

lemma Original.nearby (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : IsGreatest (Scores N Y f j) n)
    (hq : Core z b W Y q) (hv : 0 ≤ centred v q) (hd : n-m-4*(C*B) ≤ centred v q) :
    ∃ w, whole N Y w ∧ Keeps r z p w ∧
      Near N Y f j (8*(C*B)) w ∧ Narrow r W C z w := by
  obtain ⟨w,_,_,_,hi,hk,hw,hl,hs,hb⟩ := o.join_core g hr hq hv
  exact ⟨w,hw.path,hs,charge_lower hn hi hk hw (by linarith only [hd,hl]),hb⟩

end

section

open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h K m n : ℝ} {z z' : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

lemma other_scale (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K) : C ≤ K+6*C := by
  linarith only [g.large,hk]

lemma other_width (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K) (y : ℝ) :
    siteWindow y (C*W) ⊆ siteWindow y ((K+6*C)*W) := by
  intro i hi
  exact le_trans (show |(i:ℝ)-y| ≤ C*W from hi)
    (mul_le_mul_of_nonneg_right (other_scale g hk) (by linarith only [g.width]))

lemma other_link (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K)
    {y : ℝ} {i k : ℤ} (h : Link v B W C y X a c i k) :
    Link v B W (K+6*C) y Y a c i k := by
  obtain ⟨q,hq,hs⟩ := link_ride h g.replay
  refine ⟨q,⟨hq.path,hq.start,hq.finish⟩,fun d hd => other_width g hk _ (hs _ hd),?_⟩
  have hd := hq.gain
  simp only [centred_eq] at hd
  unfold cost
  linarith only [hd,mul_le_mul_of_nonneg_right (other_scale g hk) g.positive.le]

def Traces (N : ℝ) (p q : History) : Prop :=
  ∀ d, IsLayer none d → d ∈ Icc (before 0) (after N) → q.site d = p.site d

lemma trace_on (hp : whole N X p) (hq : whole N Y q)
    (hs : Traces N p q) {d : Layer} (hd : q.On none d) :
    p.On none d ∧ q.site d = p.site d := by
  have hi : d ∈ Icc (before 0) (after N) := by rw [← hq.2.1,← hq.2.2]; exact hd.2
  exact ⟨⟨hd.1,by rw [hp.2.1,hp.2.2]; exact hi⟩,hs d hd.1 hi⟩

lemma other_narrow (g : Good v r B W C z b L h X Y) (hk : 1 ≤ K)
    (o : Original v N r B W C z' X f j m p) (hq : whole N Y q)
    (hs : Traces N p q) : Narrow r W (K+6*C) z' q := by
  intro d hd ht
  obtain ⟨hu,he⟩ := trace_on o.path hq hs hd
  rw [he]
  exact other_width g hk _ (o.band d hu ht)

end

section

open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h K m n : ℝ} {z z' : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

lemma other_charge (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (o : Original v N r B W C z' X f j m p)
    (hn : IsGreatest (Scores N Y f j) n) (hd : n-m ≤ L + 4*(C*B))
    (hl : L ≤ K*B)
    (hw : Ride v Y (entrance r z') (exitLayer r z') (p.site (entrance r z'))
      (p.site (exitLayer r z')) (centred v q) q) :
    centred v q ≤ (K+6*C)*B := by
  obtain ⟨left,right,s,t,hi,hk,he⟩ := o.outer g.cutOld hr
  obtain ⟨l,h₁,_⟩ := left.raise g.replay
  obtain ⟨u,h₂,_⟩ := right.raise g.replay
  have hu := charge_upper hn hi hk ((h₁.join hw g.cutNew).join h₂ g.cutNew)
  linarith only [he,hu,hd,hl]

lemma other_middle (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (hk : 1 ≤ K) (hl : L ≤ K*B) (o : Original v N r B W C z' X f j m p)
    (hn : IsGreatest (Scores N Y f j) n) (hd : n-m ≤ L + 4*(C*B))
    (hq : whole N Y q) (hs : Traces N p q) :
    Middle v r B W (K+6*C) z' Y q := by
  let a := entrance r z'
  let c := exitLayer r z'
  have hw : q.Within a c := hr.inside hq
  have ha : IsLayer none a := .inl rfl
  have hc : IsLayer none c := .inr (.inl rfl)
  have he : q.site a = p.site a :=
    hs a ha ⟨hq.2.1.symm.trans_le hw.1,hw.2.1.trans (hw.2.2.trans_eq hq.2.2)⟩
  have he' : q.site c = p.site c :=
    hs c hc ⟨hq.2.1.symm.trans_le (hw.1.trans hw.2.1),hw.2.2.trans_eq hq.2.2⟩
  constructor
  · obtain ⟨hv,hi,hj⟩ := splice_restrict g.cutNew hq.1 ha hc hw
    exact other_charge g hr o hn hd hl ⟨hv,hi.trans he,hj.trans he',le_rfl⟩
  · intro d hd' i hi
    obtain ⟨hu,hv⟩ := o.mid.2 d hd' i hi
    change Link _ _ _ _ _ _ a d (q.site a) i ∧ Link _ _ _ _ _ _ d c i (q.site c)
    rw [he,he']
    exact ⟨other_link g hk hu,other_link g hk hv⟩

end

section

open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h K m n : ℝ} {z z' : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

lemma other_path (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (hk : 1 ≤ K) (hl : L ≤ K*B) (o : Original v N r B W C z' X f j m p)
    (hn : IsGreatest (Scores N Y f j) n) (hd : n-m ≤ L + 4*(C*B)) :
    ∃ q, Traces N p q ∧ whole N Y q ∧
      Near N Y f j ((K+6*C)*B) q ∧
      Narrow r W (K+6*C) z' q ∧ Middle v r B W (K+6*C) z' Y q := by
  obtain ⟨hp,s,t,hi,hk',he⟩ := charge_of_contender o.top o.near v
  have hu : Ride v X (before 0) (after N) p.start p.finish (centred v p) p :=
    ⟨hp,rfl,rfl,le_rfl⟩
  obtain ⟨q,hq,hs⟩ := hu.raise g.replay
  refine ⟨q,hs,hq.path,charge_lower hn hi hk' hq ?_,other_narrow g hk o hq.path hs,
    other_middle g hr hk hl o hn hd hq.path hs⟩
  linarith only [he,hl,hd,g.unit]

lemma other_evidence (g : Good v r B W C z b L h X Y) (hr : Room N r z') (hk : 1 ≤ K)
    (hl : L ≤ K*B)
    (hmax : ∀ j, ∃ m n : ℝ, IsGreatest (Scores N X f j) m ∧
      IsGreatest (Scores N Y f j) n ∧ n-m ≤ L + 4*(C*B))
    (he : Evidence v N r B W C z' X f) : Evidence v N r B W (K+6*C) z' Y f := by
  obtain ⟨p,hearly,hp⟩ := he
  choose m n hm hn hd using hmax
  have ho (j) : Original v N r B W C z' X f j (m j) (p j) :=
    ⟨hm j,(hp j).1,(hp j).2.1,(hp j).2.2⟩
  choose q hs hq hu using fun j => other_path g hr hk hl (ho j) (hn j) (hd j)
  refine ⟨q,?_,hu⟩
  rintro d ht ⟨h₁,h₂,he⟩
  obtain ⟨ha,hb⟩ := trace_on (ho false).path (hq false) (hs false) h₁
  obtain ⟨hc,hd'⟩ := trace_on (ho true).path (hq true) (hs true) h₂
  exact hearly d ht ⟨ha,hc,hb.symm.trans (he.trans hd')⟩

end

section

open Diameter (splice_restrict)

namespace Late

variable {Y : AxisZ} {p q : History} {a c a' c' : Layer} {t T : ℝ} {w : Tag}

lemma before_use (hp : p.Valid Y none) (hu : (p.restrict a c).Uses t w) :
    p.On none (before t) ∧ p.site (before t) = w.1 ∧ after t ≤ c := by
  obtain ⟨d,hd,rfl,hz⟩ := hu
  obtain ⟨he,hl⟩ := List.mem_filter.mp hd
  have ht : a < d.post ∧ d.post ≤ c := of_decide_eq_true hl
  refine ⟨(Selected.action_before hp d he).1,?_,(Count.Exc.post_form hp d he).symm.trans_le ht.2⟩
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d he
  obtain ⟨s,e,_,rfl,hpost,htag⟩ := Diameter.splice_required.mp hr
  rw [hpost]
  exact congrArg Prod.fst (Option.some.inj (htag.symm.trans hz))

lemma separate (he : Early T p q) (hp : p.Valid Y none) (hq : q.Valid Y none)
    (ht : time c ≤ T) : (p.restrict a c).SeparateUses (q.restrict a' c') := by
  intro s z hs hz
  obtain ⟨hl,hs',hr⟩ := before_use hp hs
  obtain ⟨hl',hz',_⟩ := before_use hq hz
  exact he (before s) ((Interior.time_mono hr).trans ht) ⟨hl,hl',hs'.trans hz'.symm⟩

end Late

end

section

open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h : ℝ} {z : Centre} {f : Rewards}

lemma late (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hs : ∀ j, Rising v N r B W C z X Y f h j) :
    (¬ DisjointAt N (8*(C*B)) (z.1+r) Y f) ∧
      ∀ j p, Near N Y f j (8*(C*B)) p → Visit r W z p := by
  refine ⟨?_,fun j _ hp => ((hs j).segment g hr hp).1⟩
  rintro ⟨p,he,hp⟩
  obtain ⟨_,hl,a,c,h₁,hv⟩ := (hs false).segment g hr (hp false)
  obtain ⟨_,hr',a',c',h₂,hv'⟩ := (hs true).segment g hr (hp true)
  have ht : time c ≤ z.1+b := Interior.time_mono h₁.2.2.1
  obtain ⟨t,w,hu,hu'⟩ := g.required.2.2.1 _ _ h₁ h₂ hv hv'
  exact Late.separate he hl hr' (by linarith only [ht,g.span,hr.pos]) t w hu hu'

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma original_value (hp : Near N X f j h p) :
    ∃ m : ℝ, IsGreatest (Scores N X f j) m := by
  obtain ⟨_,_,m,_,hm,_⟩ := hp
  exact ⟨m,hm⟩

lemma move_evidence (hk : 1 ≤ K)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z) (hl : L ≤ K*B)
    (ha : Reached N Y f) (he : Evidence v N r B W C z X f) :
    AfterTest N r B W C z Y f ∧
      ∀ z', Room N r z' → Evidence v N r B W C z' X f →
        Evidence v N r B W (K+6*C) z' Y f := by
  obtain ⟨p,hdis,hp⟩ := he
  choose m hm using fun j => original_value (hp j).1
  choose n hn using ha
  have o (j) : Original v N r B W C z X f j (m j) (p j) :=
    ⟨hm j,(hp j).1,(hp j).2.1,(hp j).2.2⟩
  obtain ⟨q,hq,hv,hcap,hgain⟩ := common_segment o g hr hn
  refine ⟨⟨?_,late g hr (fun j => ⟨_,_,_,o j,hn j,(o j).rise g hr (hn j)⟩)⟩,?_⟩
  · choose w hw hs h' using fun j => (o j).nearby g hr (hn j) hq hv (hgain j)
    exact ⟨w,keeps_early g hr (fun j => (o j).path) hw hs hdis,h'⟩
  · intro z' hr' he'
    exact other_evidence g hr' hk hl (fun j =>
      ⟨m j,n j,hm j,hn j,by linarith only [hgain j,hcap]⟩) he'

end

end TetrominoDeposition.Sh.Upright.Counting
