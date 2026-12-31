/- Le Chen. T:line-variance (c). Values and origins across quiet windows. -/
module

public import TetrominoDeposition.EveryJar.RepeatReaders
public import TetrominoDeposition.Graphical.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function

namespace TetrominoDeposition.EveryJar.Repeat

open Graphical Cell Cell.Retention

variable {O A D : JarHistory} {t u s T : Time} {y a x : ℤ} {g : Mark} {f e : Bool}
  {p : Key} {l : List (Key × ℤ)} {w : Set Time}

abbrev V (O : JarHistory) := jarValue O.1 O.2
abbrev Z (O : JarHistory) := jarAncestor O.1 O.2

lemma bounds : jarWindow f t ⊆ Ioc 0 t := by
  cases f
  · exact Ioo_subset_Ioc_self
  · exact Subset.rfl

lemma down (h : u ∈ jarWindow f t) : Ioc 0 u ⊆ jarWindow f t := by
  cases f
  · exact fun _ hv => ⟨hv.1,hv.2.trans_lt h.2⟩
  · exact Ioc_subset_Ioc_right h.2

lemma value_answer (ho : good O.1) (f : Bool) (t : Time) (y : ℤ) :
    Answer raise O.1 O.2 0 0 y (jarWindow f t) (V O f t y) := by
  cases f
  · rcases (show (0 : Time) ≤ t from bot_le).eq_or_lt with h | h
    · subst t
      change Answer raise O.1 O.2 0 0 y (Ioo 0 0)
        (leftLim (fun s => flow raise O.1 O.2 0 0 s y) 0)
      rw [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)]
      simpa only [Ioo_self, Ioc_self] using flow_answer reads_raise ho O.2 0 0 0 y
    · exact left_answer reads_raise ho O.2 0 h y
  · exact flow_answer reads_raise ho O.2 0 0 t y

lemma move_visible {w' : Set Time} (ho : good O.1) (hw' : ∀ v ∈ w', v ≤ t)
    (same : ∀ v, cover O.1 O.2 y v → v ∈ w → v ∈ w')
    (h : visible O.1 O.2 T y w p) :
    visible O.1 O.2 t y w' p ∧ stamp O.1 t p = stamp O.1 T p := by
  have hm := same _ (visible_cover ho.1 h) h.2.1
  obtain ⟨hr,he⟩ := arrival_spec ho.1 h.1
  have hi := arrival_of_ring ho.1 hr (hw' _ hm)
  rw [he] at hi
  have H : stamp O.1 t p = stamp O.1 T p := hi.2
  exact ⟨⟨hi.1,H.symm ▸ hm,h.2.2⟩,H⟩

lemma move_trace {w' : Set Time} (ho : good O.1) (hw : ∀ v ∈ w, v ≤ T)
    (hw' : ∀ v ∈ w', v ≤ t)
    (same : ∀ v, cover O.1 O.2 y v → (v ∈ w ↔ v ∈ w'))
    (h : jarTrace O.1 O.2 T y w l x) : jarTrace O.1 O.2 t y w' l x := by
  induction l generalizing y w w' with
  | nil =>
    rw [jarTrace] at h ⊢
    exact ⟨h.1, fun q hq => h.2 q (move_visible ho hw (fun v hc => (same v hc).mpr) hq).1⟩
  | cons z l ih =>
    obtain ⟨p,c⟩ := z
    rw [jarTrace] at h ⊢
    obtain ⟨hp,he⟩ := move_visible ho hw' (fun v hc => (same v hc).mp) h.1.1
    have ht := hw' _ hp.2.1
    rw [he] at ht
    refine ⟨⟨hp, fun q hq => ?_⟩,h.2.1,?_,?_⟩
    · obtain ⟨hv,hv'⟩ := move_visible ho hw (fun v hc => (same v hc).mpr) hq
      rw [he, ← hv']
      exact h.1.2 q hv
    · rw [he]; exact h.2.2.1
    · rw [he]
      exact ih (w := Ioo 0 (stamp O.1 T p)) (fun _ hv => hv.2.le.trans (hw _ h.1.1.2.1))
        (fun _ hv => hv.2.le.trans ht) (fun _ _ => Iff.rfl) h.2.2.2

lemma origin (paths : JarParentPaths) (ho : good O.1) (ht : t ≤ T)
    (h : jarTrace O.1 O.2 T y (jarWindow f t) l x) : Z O f t y = x := by
  have eq := (((paths _ ho O.2).2 t |>.1 f).2.2 y |>.1 l x).mp
    (move_trace ho (fun _ hv => (bounds hv).2.trans ht)
      (fun _ hv => (bounds hv).2) (fun _ _ => Iff.rfl) h)
  exact congrArg Prod.snd eq.symm

lemma quiet (paths : JarParentPaths) (ho : good O.1)
    (same : ∀ v, cover O.1 O.2 y v → (v ∈ jarWindow f t ↔ v ∈ jarWindow e s)) :
    V O f t y = V O e s y ∧ Z O f t y = Z O e s y := by
  refine ⟨((value_answer ho f t y).window same).unique reads_raise ho.1
    (value_answer ho e s y),?_⟩
  exact (origin paths ho le_rfl (move_trace ho (fun _ hv => (bounds hv).2)
    (fun _ hv => (bounds hv).2) same (selected_trace paths ho f t y))).symm

lemma launch (ho : good O.1) (fire : fires O.1 O.2 a u g) (hit : y-a ∈ footprint g) :
    V O true u y = raise g (y-a) (shift a (V O false u)) := by
  apply (value_answer ho true u y).unique reads_raise ho.1
  refine .node (u := u) (w := Ioc 0 u) ⟨⟨fire.1.1,le_rfl⟩,fire,hit,fun _ hv _ => hv.2⟩ _ ?_
  intro c _
  rw [shift,add_comm c a]; exact value_answer ho false u (a+c)

lemma answer_mono (ho : good O.1) {q : ℕ} (h : Answer raise O.1 O.2 0 0 y w q)
    (sub : jarWindow e s ⊆ w) : V O e s y ≤ q := by
  induction h with
  | leaf none =>
    exact le_of_eq ((value_answer ho e s _).unique reads_raise ho.1
      (.leaf (fun v hv => none v (sub hv))))
  | @node y w u a g last H child ih =>
    by_cases hu : u ∈ jarWindow e s
    · apply le_of_eq
      apply (value_answer ho e s y).unique reads_raise ho.1
      exact .node ⟨hu,last.fire,last.hit,fun v hv => last.maximal v (sub hv)⟩ H child
    have incl : jarWindow e s ⊆ Ioo 0 u := fun _ hv =>
      ⟨(bounds hv).1,lt_of_not_ge fun hle => hu (down hv ⟨last.fire.1.1,hle⟩)⟩
    have b := ih (y-a) (step_bounds g _ last.hit).1 incl
    rw [add_sub_cancel] at b
    exact b.trans (raises_top last.hit H).le

lemma mono (ho : good O.1) (sub : jarWindow e s ⊆ jarWindow f t) :
    V O e s y ≤ V O f t y := answer_mono ho (value_answer ho f t y) sub

end TetrominoDeposition.EveryJar.Repeat
