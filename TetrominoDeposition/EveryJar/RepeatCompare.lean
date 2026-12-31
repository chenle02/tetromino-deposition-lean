/- Le Chen. T:line-variance (c). The leftmost tie and inclusion of marked sites. -/
module

public import TetrominoDeposition.EveryJar.RepeatFaces

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function

namespace TetrominoDeposition.EveryJar.Repeat

open Graphical Cell Cell.Retention

variable {O A D : JarHistory} {t u s T : Time} {y a x : ℤ} {g : Mark} {f e : Bool}
  {p : Key} {l : List (Key × ℤ)} {w : Set Time}

/-- If the later winner has not risen, it already won the earlier tie. -/
lemma winner (rule : JarParentRule) {H K : Profile ℕ}
    (le : ∀ c ∈ readers g, H c ≤ K c)
    (eq : H (jarOffset g K) = K (jarOffset g K)) :
    jarOffset g H = jarOffset g K := by
  obtain ⟨h₁,h₂⟩ := (rule g H).2.2.2.1 _ (rule g K).1
  obtain ⟨h₃,h₄⟩ := (rule g K).2.2.2.1 _ (rule g H).1
  have hl := le _ (rule g H).1
  unfold jarScore at *
  exact le_antisymm (h₂ (by omega)) (h₄ (by omega))

def Marked (O A : JarHistory) (f : Bool) (t : Time) (y : ℤ) : Prop :=
  V O f t y ≤ V A f t y ∧
    (Z O f t y = 0 ∨ V O f t y < V A f t y → Z A f t y = 0)

structure Extends (O A : JarHistory) : Prop where
  old : good O.1
  new : good A.1
  copy : ∀ a u g, fires O.1 O.2 a u g → fires A.1 A.2 a u g
  extra : ∀ a u g, fires A.1 A.2 a u g → ¬fires O.1 O.2 a u g → jarEligible A u a g = true

lemma Extends.cover (h : Extends O A) (hc : Graphical.cover O.1 O.2 y u) :
    Graphical.cover A.1 A.2 y u := by
  obtain ⟨i,m,hr,hj⟩ := hc
  exact ⟨i,m,h.copy _ _ _ hr,hj⟩

lemma after (paths : JarParentPaths) (ho : good O.1)
    (fire : fires O.1 O.2 a u g) (hit : y-a ∈ footprint g) :
    Z O true u y = Z O false u (jarInput O u a g) := by
  have h := ((paths _ ho O.2).2 u).2.2 a g fire y
  rw [jarParent, ite_eq_left hit] at h
  exact h

lemma input_dichotomy (rule : JarParentRule)
    (ih : ∀ c ∈ readers g, Marked O A false u (a+c)) :
    (jarOffset g (shift a (V O false u)) = jarOffset g (shift a (V A false u)) ∧
      V O false u (jarInput A u a g) = V A false u (jarInput A u a g)) ∨
      V O false u (jarInput A u a g) < V A false u (jarInput A u a g) := by
  have le (c) (hc : c ∈ readers g) :
      shift a (V O false u) c ≤ shift a (V A false u) c := by
    rw [shift,shift,add_comm c a]
    exact (ih c hc).1
  rcases (le _ (rule g (shift a (V A false u))).1).eq_or_lt with eq|lt
  · refine .inl ⟨winner rule le eq,?_⟩
    rw [shift,shift,add_comm _ a] at eq
    exact eq
  · rw [shift,shift,add_comm _ a] at lt
    exact .inr lt

lemma preserve_input (rule : JarParentRule)
    (ih : ∀ c ∈ readers g, Marked O A false u (a+c))
    (h : Z O false u (jarInput O u a g) = 0) :
    Z A false u (jarInput A u a g) = 0 := by
  apply (ih _ (rule g (shift a (V A false u))).1).2
  rcases input_dichotomy rule ih with ⟨eq,_⟩|lt
  · have he : jarInput O u a g = jarInput A u a g := congrArg (a + ·) eq
    rw [he] at h
    exact .inl h
  · exact .inr lt

lemma common (rule : JarParentRule) (paths : JarParentPaths) (h : Extends O A)
    (fo : fires O.1 O.2 a u g) (hit : y-a ∈ footprint g)
    (ih : ∀ c ∈ readers g, Marked O A false u (a+c)) :
    Marked O A true u y := by
  have fa := h.copy _ _ _ fo
  let H := shift a (V O false u)
  let K := shift a (V A false u)
  have eo := (rule g H).2.2.2.2.1 _ hit
  have ea := (rule g K).2.2.2.2.1 _ hit
  have lo := launch h.old fo hit
  have la := launch h.new fa hit
  change V O true u y = raise g (y-a) H at lo
  change V A true u y = raise g (y-a) K at la
  constructor
  · have ub := (raise_max g (y-a) K).2 _ (rule g H).1
    have le : H (jarOffset g H) ≤ K (jarOffset g H) := by
      unfold H K shift
      rw [add_comm _ a]
      exact (ih _ (rule g H).1).1
    omega
  rw [after paths h.old fo hit, after paths h.new fa hit]
  rintro (hz|lt)
  · exact preserve_input rule ih hz
  rcases input_dichotomy rule ih with ⟨eq,ev⟩|gain
  · change jarOffset g H = jarOffset g K at eq
    rw [eq] at eo
    have ee : H (jarOffset g K) = K (jarOffset g K) := by
      rw [show H = shift a (V O false u) from rfl,shift]
      change _ = V A false u (jarOffset g K + a)
      rw [add_comm _ a]
      exact ev
    omega
  · exact (ih _ (rule g K).1).2 (.inr gain)

lemma compare (rule : JarParentRule) (paths : JarParentPaths) (h : Extends O A)
    (f : Bool) (t : Time) (y : ℤ) : Marked O A f t y := by
  obtain ⟨k,hk⟩ := depth_window h.new y 0 (w := jarWindow f t) (t := t)
    (fun _ hv => bounds hv)
  generalize k+1 = n at hk
  induction n generalizing y f t with
  | zero => exact (hk trivial).elim
  | succ n ih =>
    rcases last_or_none h.new.1 A.2 y (w := jarWindow f t) (t := t)
        (fun _ hv => (bounds hv).2) with none|⟨u,a,g,last⟩
    · have init (X : JarHistory) (hx : good X.1) (no : ∀ v ∈ jarWindow f t, ¬cover X.1 X.2 y v) :
          V X f t y = 0 ∧ Z X f t y = y := by
        have e := quiet (O := X) (y := y) (f := f) (t := t) (e := true) (s := 0)
          paths hx (fun v hc => ⟨fun hv => (no v hv hc).elim,
            fun hv => (hv.1.not_ge hv.2).elim⟩)
        refine ⟨e.1.trans ?_, e.2.trans ?_⟩
        · exact congrFun (flow_init reads_raise hx.1 X.2 (0 : Profile ℕ)
            (show (0 : Time) ≤ 0 from le_rfl)) y
        · unfold Z jarAncestor
          rw [(paths _ hx X.2).1]
      obtain ⟨eo,zo⟩ := init O h.old (fun v hv hc => none v hv (h.cover hc))
      obtain ⟨ea,za⟩ := init A h.new none
      unfold Marked
      rw [eo,ea,zo,za]
      simp
    have sub : ∀ v, cover A.1 A.2 y v →
        (v ∈ jarWindow f t ↔ v ∈ jarWindow true u) := fun v hc =>
      ⟨fun hv => ⟨(bounds hv).1,last.maximal _ hv hc⟩,fun hv => down last.mem hv⟩
    obtain ⟨ea,za⟩ := quiet paths h.new sub
    have next (c) (hc : c ∈ readers g) : Marked O A false u (a+c) :=
      ih false u (a+c) (last.shorter hk hc)
    unfold Marked
    rw [ea,za]
    by_cases fo : fires O.1 O.2 a u g
    · obtain ⟨eo,zo⟩ := quiet paths h.old (fun v hc => sub v (h.cover hc))
      rw [eo,zo]
      exact common rule paths h fo last.hit next
    have miss : ¬cover O.1 O.2 y u := by
      rintro ⟨i,m,hi,_⟩
      obtain ⟨rfl,rfl⟩ := same_launch h.new.1 last.fire (h.copy _ _ _ hi)
      exact fo hi
    have eo := quiet paths h.old (f := f) (t := t) (e := false) (s := u) (y := y)
      (fun v hc => ⟨fun hv => ⟨(bounds hv).1,lt_of_le_of_ne
        (last.maximal v hv (h.cover hc)) (fun eq => miss (eq ▸ hc))⟩,
        fun hv => down last.mem ⟨hv.1,hv.2.le⟩⟩)
    rw [eo.1]
    refine ⟨?_, fun _ => ?_⟩
    · have b := (next (y-a) (step_bounds g _ last.hit).1).1
      rw [add_sub_cancel] at b
      rw [launch h.new last.fire last.hit]
      have gain := raises_top last.hit (shift a (V A false u))
      rw [shift,sub_add_cancel] at gain
      exact b.trans gain.le
    · rw [after paths h.new last.fire last.hit]
      exact of_decide_eq_true (h.extra a u g last.fire fo)

lemma preserve (rule : JarParentRule) (paths : JarParentPaths) (h : Extends O A)
    (test : jarEligible O u a g = true) : jarEligible A u a g = true := by
  apply decide_eq_true
  exact preserve_input rule (fun c _ => compare rule paths h false u (a+c))
    (of_decide_eq_true test)

end TetrominoDeposition.EveryJar.Repeat
