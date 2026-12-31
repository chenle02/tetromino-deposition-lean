/-
Closed observations give the new value at a launch. Open observations
give the left limit. Quiet intervals on either side turn these statements
about individual queries into path properties, without a global event list.
-/
module

public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

open Function Filter Set
open scoped Topology

namespace TetrominoDeposition.Graphical

variable {A : Type} {F : Rule A} {n : Counts} {b : Marks} {h : Profile A}
  {s r t u : Time} {a x : ℤ} {g : Mark} {y : A}

lemma flow_init (hF : Reads F) (hn : regular n) (b : Marks) (h : Profile A)
    (ht : t ≤ s) : flow F n b s h t = h := by
  funext x
  apply Answer.flow_eq _ hF hn
  exact .leaf fun _ hu => (hu.1.not_ge (hu.2.trans ht)).elim

lemma flow_quiet (hF : Reads F) (hn : good n) (s : Time) (h : Profile A)
    (hrt : r ≤ t) (hq : ∀ v ∈ Ioc r t, ¬cover n b x v) :
    flow F n b s h r x = flow F n b s h t x := by
  symm
  refine ((flow_answer hF hn b s h r x).window ?_).flow_eq hF hn.1
  intro u hc
  exact ⟨fun hu => ⟨hu.1, hu.2.trans hrt⟩, fun hu =>
    ⟨hu.1, le_of_not_gt fun hgt => hq u ⟨hgt, hu.2⟩ hc⟩⟩

lemma open_window (hn : regular n) (b : Marks) (x : ℤ) (s u : Time) :
    ∀ᶠ t in 𝓝[<] u, ∀ v, cover n b x v → (v ∈ Ioo s u ↔ v ∈ Ioc s t) := by
  filter_upwards [quiet_left hn b x u, self_mem_nhdsWithin] with t ht htu
  intro v hc
  exact ⟨fun hv => ⟨hv.1, le_of_not_gt fun hgt => ht v ⟨hgt, hv.2⟩ hc⟩,
    fun hv => ⟨hv.1, hv.2.trans_lt htu⟩⟩

variable [TopologicalSpace A]

lemma Answer.left (hy : Answer F n b s h x (Ioo s u) y) (hF : Reads F) (hn : regular n) :
    Tendsto (fun t => flow F n b s h t x) (𝓝[<] u) (𝓝 y) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [open_window hn b x s u] with t ht
  exact (hy.window ht).flow_eq hF hn

theorem flow_cadlag (hF : Reads F) (hn : good n) (b : Marks) (s : Time) (h : Profile A)
    (x : ℤ) : IsCadlag (fun t => flow F n b s h t x) := by
  constructor
  · intro t
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [quiet_right hn.1 b x t, self_mem_nhdsWithin] with u hu htu
    exact (flow_quiet hF hn s h (le_of_lt htu) hu).symm
  · intro t
    obtain ⟨y, hy⟩ := answer_exists F hn b h (w := Ioo s t) (s := s) (t := t)
      (fun _ hu => ⟨hu.1, hu.2.le⟩) x
    exact ⟨y, hy.left hF hn.1⟩

variable [T2Space A]

lemma left_answer (hF : Reads F) (hn : good n) (b : Marks) (h : Profile A)
    (hu : s < u) (x : ℤ) :
    Answer F n b s h x (Ioo s u) (leftLim (fun t => flow F n b s h t x) u) := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨s, hu⟩
  obtain ⟨y, hy⟩ := answer_exists F hn b h (w := Ioo s u) (s := s) (t := u)
    (fun _ hv => ⟨hv.1, hv.2.le⟩) x
  rw [leftLim_eq_of_tendsto (hy.left hF hn.1)]
  exact hy

theorem flow_solution (hF : Reads F) (hn : good n) (b : Marks) (s : Time)
    (h : Profile A) : Solution F n b s h (flow F n b s h) := by
  refine ⟨fun _ ht => flow_init hF hn.1 b h ht, flow_cadlag hF hn b s h,
    fun _ _ _ _ hrt hq => flow_quiet hF hn s h hrt hq, ?_⟩
  intro u hu a g ha j hj
  have l : Last n b (a+j) (Ioc s u) u a g :=
    ⟨⟨hu, le_rfl⟩, ha, by simpa using hj, fun _ hv _ => hv.2⟩
  let v : Profile A := fun c => leftLim (fun t => flow F n b s h t (a+c)) u
  have tree := Answer.node (F := F) (s := s) (h := h) l v
    (fun c _ => left_answer hF hn b h hu (a+c))
  simpa only [add_sub_cancel_left] using tree.flow_eq hF hn.1

end TetrominoDeposition.Graphical
