/-
Le Chen. Histories in a panel seen from another time and another site, or in a mirror.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PanelShift.Closure
public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Cell.ReflectStep

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.GainMove

open Cell (AxisZ Tag)
open Diameter (panel)
open Graphical (readers weight)
open PanelShift

variable {X Y : AxisZ} {a b t r : ℝ} {e : ℤˣ} {d : ℤ} {p : History}

/-- The change of site i ↦ e i + d with a sign e. -/
def siteAt (e : ℤˣ) (d i : ℤ) : ℤ := e*i+d
def tagAt (e : ℤˣ) (d : ℤ) (z : Tag) : Tag := (siteAt e d z.1,z.2)

def entryAt (r : ℝ) (e : ℤˣ) (d : ℤ) (s : Decision) : Decision :=
  ⟨slide r s.post,s.tag.map (tagAt e d),e*s.move⟩

/-- The history after a shift of time by r and the change of site. -/
def put (r : ℝ) (e : ℤˣ) (d : ℤ) (p : History) : History :=
  ⟨slide r p.first,slide r p.last,siteAt e d p.start,p.steps.map (entryAt r e d)⟩

lemma site_undo (i : ℤ) : siteAt e d (siteAt e (-(e*d)) i) = i := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [siteAt]

lemma site_undo' (i : ℤ) : siteAt e (-(e*d)) (siteAt e d i) = i := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [siteAt]

lemma tag_undo (z : Option Tag) :
    (z.map (tagAt e (-(e*d)))).map (tagAt e d) = z := by
  cases z <;> simp [tagAt,site_undo]

lemma traced_move (l : List ℤ) (x : ℤ) (k : ℕ) :
    Cell.tracedSites (l.map (fun m => (e:ℤ)*m)) (siteAt e d x) k =
      siteAt e d (Cell.tracedSites l x k) := by
  induction l generalizing x k with
  | nil => rfl
  | cons c l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons,Cell.tracedSites]
      rw [← ih]
      congr 1
      simp only [siteAt]; ring

lemma put_word (r : ℝ) (e : ℤˣ) (d : ℤ) (p : History) :
    (put r e d p).word = p.word.map (fun m => (e:ℤ)*m) := by
  simp only [History.word,put,List.map_map]
  rfl

lemma put_prefix (r : ℝ) (e : ℤˣ) (d : ℤ) (x : Layer) (l : List Decision) :
    ((l.map (entryAt r e d)).takeWhile fun s => decide (s.post ≤ slide r x)).length =
      (l.takeWhile fun s => decide (s.post ≤ x)).length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have he : (entryAt r e d s).post ≤ slide r x ↔ s.post ≤ x := slide_le
    simp only [List.map_cons,List.takeWhile_cons,he]
    split <;> simp [ih]

lemma put_site (r : ℝ) (e : ℤˣ) (d : ℤ) (p : History) (x : Layer) :
    (put r e d p).site (slide r x) = siteAt e d (p.site x) := by
  rw [History.site,put_word]
  exact (congrArg (Cell.tracedSites (p.word.map _) (siteAt e d p.start))
    (put_prefix r e d x p.steps)).trans (traced_move _ _ _)

lemma put_duration (r : ℝ) (e : ℤˣ) (d : ℤ) (p : History) :
    (put r e d p).duration = p.duration := by
  change time p.last + r - (time p.first + r) = time p.last - time p.first
  exact add_sub_add_right_eq_sub _ _ _

/-- Every recorded step of an ordinary path has a tag and an allowed move. -/
def Tagged (p : History) : Prop :=
  ∀ s ∈ p.steps, ∃ z, s.tag = some z ∧ s.move ∈ readers (Cell.cell z.2)

lemma tagged (h : p.Valid X none) : Tagged p := by
  intro s hs
  obtain ⟨hok,_,x,_,hq⟩ := h.2.2.2.2.1 s hs
  obtain ⟨u,c,_,_,_,hz⟩ := required_launch hq
  refine ⟨_,hz,?_⟩
  rw [Decision.Allowed,hz] at hok
  exact hok

lemma move_allowed {c : Bool} {m : ℤ} (h : m ∈ readers (Cell.cell c)) :
    (e:ℤ)*m ∈ readers (Cell.cell c) ∧
      weight (Cell.cell c) 0 (e*m) = weight (Cell.cell c) 0 m := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using h
  · simpa using Cell.reflect_offsets c h

lemma put_reward (h : Tagged p) : (put r e d p).reward = p.reward := by
  simp only [History.reward,put,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  obtain ⟨z,hz,hm⟩ := h s hs
  simp only [Function.comp,entryAt,Decision.reward,hz,Option.map_some]
  exact (move_allowed hm).2

lemma put_cost (h : Tagged p) (v : ℝ) : (put r e d p).cost v = p.cost v := by
  rw [History.cost,put_duration,put_reward h,History.cost]

lemma put_required {i : ℤ} {x y : Layer} {z : Option Tag} (hr : a+r = b)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) (tagAt e d z))
    (hx : before a ≤ x) (hy : y ≤ before (a+t)) (hd : Required X none i x y z) :
    Required Y none (siteAt e d i) (slide r x) (slide r y) (z.map (tagAt e d)) := by
  obtain ⟨u,c,hu,rfl,rfl,rfl⟩ := required_launch hd
  refine .inl ⟨u+r,c,?_,rfl,rfl,rfl⟩
  have he := h (u-a) (window hx hy) (i,c)
  rw [add_sub_cancel,← hr,add_comm a r,add_assoc,add_sub_cancel,add_comm r u] at he
  exact he.mp hu

/-- Launches that agree in the window after the change give the same paths. -/
theorem put_panel (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) (tagAt e d z))
    (hp : panel a t X p) : panel b t Y (put (b-a) e d p) := by
  set r := b-a with hrdef
  have hr : a+r = b := add_sub_cancel _ _
  have hf : (put r e d p).first = before b := by
    change slide r p.first = _
    rw [hp.2.1,slide_before,hr]
  have hl : (put r e d p).last = before (b+t) := by
    change slide r p.last = _
    rw [hp.2.2,carry_last,hr]
  have hback : ∀ s ∈ Ico 0 t, ∀ z,
      Launch Y (b+s) z ↔ Launch X (a+s) (tagAt e (-(e*d)) z) := by
    intro s hs z
    have := h s hs (tagAt e (-(e*d)) z)
    rw [show tagAt e d (tagAt e (-(e*d)) z) = z by simp [tagAt,site_undo]] at this
    exact this.symm
  refine ⟨⟨?_,?_,slide_le.mpr hp.1.2.2.1,?_,?_,?_⟩,hf,hl⟩
  · rw [hf]; exact .inl rfl
  · rw [hl]; exact .inl rfl
  · exact hp.1.2.2.2.1.map (entryAt r e d) (fun _ _ he => slide_strict r he)
  · intro s hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
    obtain ⟨-,hu,x,hx,hq⟩ := hp.1.2.2.2.2.1 c hc
    obtain ⟨z,hz,hm⟩ := tagged hp.1 c hc
    refine ⟨?_,slide_le.mpr hu,slide r x,slide_le.mpr hx,?_⟩
    · simp only [Decision.Allowed,entryAt,hz,Option.map_some]
      exact (move_allowed hm).1
    rw [put_site]
    exact put_required hr h (hp.2.1.symm.trans_le hx) (hu.trans_eq hp.2.2) hq
  · intro x y z hx hy hq
    have hneg : b + -r = a := by rw [← hr,add_neg_cancel_right]
    have hq' := put_required hneg hback (hf.symm.trans_le hx) (hy.trans_eq hl) hq
    have he : (put r e d p).site x = siteAt e d (p.site (slide (-r) x)) := by
      rw [← put_site r e d p,slide_undo]
    rw [he,site_undo'] at hq'
    have h1 : p.first ≤ slide (-r) x := by
      apply (slide_le (r := r)).mp
      rw [slide_undo]; exact hx
    have h2 : slide (-r) y ≤ p.last := by
      apply (slide_le (r := r)).mp
      rw [slide_undo]; exact hy
    obtain ⟨s,hs,hy',hz⟩ := hp.1.2.2.2.2.2 _ _ _ h1 h2 hq'
    refine ⟨entryAt r e d s,List.mem_map.mpr ⟨s,hs,rfl⟩,?_,?_⟩
    · change slide r s.post = y
      rw [hy',slide_undo]
    · change s.tag.map (tagAt e d) = z
      rw [hz,tag_undo]

lemma put_finish (r : ℝ) (e : ℤˣ) (d : ℤ) (p : History) :
    (put r e d p).finish = siteAt e d p.finish := put_site r e d p p.last

lemma slide_layer {c : Layer} (h : IsLayer none c) : IsLayer none (slide r c) := by
  rcases h with h | h | h
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl
  · exact absurd rfl h.1

/-- Every layer of the new path comes from a layer of the old one. -/
lemma put_on {c : Layer} (h : (put r e d p).On none c) :
    p.On none (slide (-r) c) ∧ slide r (slide (-r) c) = c := by
  refine ⟨⟨slide_layer h.1,?_,?_⟩,slide_undo r c⟩
  · apply (slide_le (r := r)).mp
    rw [slide_undo]; exact h.2.1
  · apply (slide_le (r := r)).mp
    rw [slide_undo]; exact h.2.2

lemma put_confined {J J' : Set ℤ} (hJ : ∀ i ∈ J, siteAt e d i ∈ J') (h : p.Confined none J) :
    (put r e d p).Confined none J' := by
  intro c hc
  obtain ⟨h1,h2⟩ := put_on hc
  rw [← h2,put_site]
  exact hJ _ (h _ h1)

end TetrominoDeposition.Shells.GainMove
