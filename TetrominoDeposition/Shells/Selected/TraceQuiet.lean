/-
Le Chen. Disjoint histories have no coincident decisions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.TraceMask
public import TetrominoDeposition.Shells.Selected.PatchDef
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (meshLeft meshRight mesh_span mesh_faces Visible Probe probe probe_read
  probe_pair slab_on)

variable {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t L : ℝ} {X Y : AxisZ} {p q : History} {D : Fin n → Finset ℤ}

lemma launch_unique (hX : RegularAxis X) {s : ℝ} {z w : Cell.Tag}
    (hz : Launch X s z) (hw : Launch X s w) : z = w := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  have h : GoodHalf (if 0 < s then Cell.storeField (Cell.fieldOf n b)
      else Cell.storeField (Cell.fieldOf m c)) := by
    split
    · exact ⟨n,b,hn,rfl⟩
    · exact ⟨m,c,hm,rfl⟩
  exact h.unique (t := |s|.toNNReal) hz hw

lemma action_before (hp : p.Valid X none) (d : Decision) (hd : d ∈ p.steps) :
    p.On none (before (time d.post)) ∧ ∃ e, Launch X (time d.post)
      (p.site (before (time d.post)), e) := by
  obtain ⟨_,hb,c,hc,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨s,e,hs,rfl,he,_⟩ := Diameter.splice_required.mp hr
  rw [he] at hb ⊢
  exact ⟨⟨.inl rfl,hc,(Diameter.splice_before_lt_after s).le.trans hb⟩,e,hs⟩

lemma apart_times (hX : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    (h : p.Apart q none) (d e : Decision) (hd : d ∈ p.steps) (he : e ∈ q.steps) :
    time d.post ≠ time e.post := by
  obtain ⟨hc,i,hi⟩ := action_before hp d hd
  obtain ⟨hc',k,hk⟩ := action_before hq e he
  intro ht
  rw [ht] at hc hi
  exact h _ ⟨hc,hc',congrArg Prod.fst (launch_unique hX hi hk)⟩

private lemma trace_idle_steps {b c : Layer} (hbc : b ≤ c) (l : List Decision)
    (h : ∀ d ∈ l, d.post ∉ Icc b c) :
    l.takeWhile (fun d => decide (d.post ≤ b)) = l.takeWhile (fun d => decide (d.post ≤ c)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have h' := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    by_cases hd : d.post ≤ c
    · have hb : d.post ≤ b := le_of_not_ge fun hh => h d List.mem_cons_self ⟨hh,hd⟩
      simp [List.takeWhile,hd,hb,h']
    · have hb : ¬ d.post ≤ b := fun he => hd (he.trans hbc)
      simp [List.takeWhile,hd,hb]

lemma trace_idle {b c u : Layer} (hu : u ∈ Icc b c)
    (h : ∀ d ∈ p.steps, d.post ∉ Icc b c) : p.site b = p.site u := by
  rw [History.site,History.site,trace_idle_steps hu.1 _ (fun d hd hh =>
    h d hd ⟨hh.1,hh.2.trans hu.2⟩)]

end TetrominoDeposition.Shells.Selected
