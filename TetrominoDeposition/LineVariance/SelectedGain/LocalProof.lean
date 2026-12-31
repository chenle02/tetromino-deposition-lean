/- Le Chen. L:jar-local and stability of the selected spacing. Book, Chapter 13. -/
module

public import TetrominoDeposition.LineVariance.SelectedGain.LocalTarget
import TetrominoDeposition.Graphical.Row

public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar Landing

theorem localFromRules : LocalFromRules := by
  intro offsets parents choice nextCut
  have width4 (g : Mark) : (width g : ℤ) ≤ 4 := by exact_mod_cast (offsets g).2.1
  have hit (g : Mark) (x : ℤ) (hx : x ∈ footprint g) : 0 ≤ x ∧ x ≤ 3 := by
    rw [(offsets g).2.2.1, Finset.mem_Icc] at hx
    have := width4 g
    omega
  have reader (g : Mark) (x : ℤ) (hx : x ∈ readers g) : -1 ≤ x ∧ x ≤ 4 := by
    have := width4 g
    cases hg : g.2 with
    | false =>
      rw [(offsets g).2.2.2.1 hg, Finset.mem_Icc] at hx
      omega
    | true =>
      rw [((offsets g).2.2.2.2.1 hg).1, Finset.mem_Icc] at hx
      omega
  have apart {a b x : ℤ} (h : 12 < |a - b|) (hx : |x - a| ≤ 8) : 4 < |x - b| := by
    by_contra! he
    exact h.not_ge (abs_le.mpr (by have := abs_le.mp hx; have := abs_le.mp he; omega))
  -- Forward updates and the selected inputs depend only on the readers.
  have fr (z : JarLetter) (h h' : Profile ℕ) (eq : ∀ x : ℤ, |x - z.1| ≤ 8 → h x = h' x) :
      parent z h = parent z h' ∧
      ∀ x : ℤ, |x - z.1| ≤ 8 → update z h x = update z h' x := by
    have hr (c : ℤ) (hc : c ∈ readers z.2) : shift z.1 h c = shift z.1 h' c :=
      eq _ (abs_le.mpr (by have := reader _ _ hc; omega))
    have land := landing_eq hr
    have filt : (readers z.2).filter (fun c => jarScore z.2 (shift z.1 h) c =
        (landing z.2 (shift z.1 h) : ℤ)) = (readers z.2).filter
        (fun c => jarScore z.2 (shift z.1 h') c = (landing z.2 (shift z.1 h') : ℤ)) := by
      refine Finset.filter_congr fun c hc => ?_
      simp only [jarScore, hr c hc, land]
    have eo : jarOffset z.2 (shift z.1 h) = jarOffset z.2 (shift z.1 h') := by
      unfold jarOffset
      rw [filt]
    constructor
    · funext x
      simp only [parent, jarParent, eo]
    · intro x hx
      simp only [update, raise_eq (x - z.1) hr, eq x hx]
  have fw (z : JarLetter) (h : Profile ℕ) (x : ℤ) :
      (4 < |x - z.1| → update z h x = h x ∧ parent z h x = x) ∧
      (x - z.1 ∈ footprint z.2 → z.1 - 1 ≤ parent z h x ∧ parent z h x ≤ z.1 + 4) := by
    constructor
    · intro far
      have out : x - z.1 ∉ footprint z.2 := fun hx =>
        far.not_ge (abs_le.mpr (by have := hit _ _ hx; omega))
      simp [update, parent, jarParent, out]
    · intro inside
      have hpar := parents z.2 (shift z.1 h)
      have lo := hpar.2.1
      have hi := hpar.2.2.1.trans (width4 z.2)
      simp only [parent, jarParent, ite_eq_left inside]
      omega
  have fs (z w : JarLetter) (far : 12 < |z.1 - w.1|) (h : Profile ℕ) :
      update z (update w h) = update w (update z h) ∧
      ∀ x : ℤ, parent w h (parent z (update w h) x) =
        parent z h (parent w (update z h) x) := by
    have rev : 12 < |w.1 - z.1| := by rw [abs_sub_comm]; exact far
    have r := fr z (update w h) h fun x hx => ((fw w h x).1 (apart far hx)).1
    have l := fr w (update z h) h fun x hx => ((fw z h x).1 (apart rev hx)).1
    have stay (a : JarLetter) (x : ℤ) (hx : |x - a.1| ≤ 4) :
        |parent a h x - a.1| ≤ 8 := by
      by_cases inside : x - a.1 ∈ footprint a.2
      · have := (fw a h x).2 inside
        exact abs_le.mpr (by omega)
      · simpa [parent, jarParent, inside] using (hx.trans (by norm_num : (4:ℤ) ≤ 8))
    constructor
    · funext x
      by_cases hz : |x - z.1| ≤ 4
      · have hz' : |x - z.1| ≤ 8 := by omega
        rw [r.2 x hz', ((fw w (update z h) x).1 (apart far hz')).1]
      · rw [((fw z (update w h) x).1 (lt_of_not_ge hz)).1]
        by_cases hw : |x - w.1| ≤ 8
        · rw [l.2 x hw]
        rw [((fw w (update z h) x).1 (by omega)).1, ((fw w h x).1 (by omega)).1,
          ((fw z h x).1 (lt_of_not_ge hz)).1]
    · intro x
      rw [r.1, l.1]
      by_cases hz : |x - z.1| ≤ 4
      · rw [((fw w h _).1 (apart far (stay z x hz))).2,
          ((fw w h x).1 (apart far (by omega))).2]
      rw [((fw z h x).1 (lt_of_not_ge hz)).2]
      by_cases hw : |x - w.1| ≤ 4
      · rw [((fw z h _).1 (apart rev (stay w x hw))).2]
      rw [((fw w h x).1 (lt_of_not_ge hw)).2, ((fw z h x).1 (lt_of_not_ge hz)).2]
  -- Agreement sees both boundary sites of any nearby cut.
  have identify (a : ℤ) (s r : JarState) (eq : agree a s r) (hs : nearCut a s.2) :
      s.2 = r.2 := by
    unfold nearCut at hs
    have h := (eq s.2 (abs_le.mpr (by omega))).2
    have h' := (eq (s.2 + 1) (abs_le.mpr (by omega))).2
    omega
  have tests (a : ℤ) (s r : JarState) (eq : agree a s r) (hs : nearCut a s.2) (g : Mark) :
      jarThreshold g s.1 s.2 = jarThreshold g r.1 r.2 := by
    rw [← identify a s r eq hs]
    apply (choice g s.2).2.1
    intro x hx
    rw [Finset.mem_Icc] at hx
    unfold nearCut at hs
    have := width4 g
    exact (eq x (abs_le.mpr (by omega))).1
  have side (a : ℤ) (s r : JarState) (eq : agree a s r) (g : Mark) :
      a < jarThreshold g s.1 s.2 ↔ a < jarThreshold g r.1 r.2 := by
    by_cases hs : nearCut a s.2
    · rw [tests a s r eq hs g]
    have rev : agree a r s := fun x hx => ⟨(eq x hx).1.symm, (eq x hx).2.symm⟩
    by_cases hr : nearCut a r.2
    · rw [tests a r s rev hr g]
    have h := (eq a (by simp)).2
    have l := (choice g s.2).1 s.1
    have u := (choice g r.2).1 r.1
    have := width4 g
    unfold nearCut at hs hr
    omega
  have br (z : JarLetter) (s r : JarState) (eq : agree z.1 s r) :
      copySite s z = copySite r z ∧ agree z.1 (back s z) (back r z) := by
    have left := side z.1 s r eq z.2
    have dep : jarDepart z.2 s.1 z.1 = jarDepart z.2 r.1 z.1 := by
      refine Finset.sup_congr rfl fun j hj => ?_
      have close : |z.1 + j - z.1| ≤ 8 := abs_le.mpr (by have := hit _ _ hj; omega)
      rw [(eq _ close).1]
    constructor
    · have e : jarThreshold z.2 s.1 s.2 ≤ z.1 ↔ jarThreshold z.2 r.1 r.2 ≤ z.1 := by
        omega
      simp only [copySite, jarAssign, e]
    intro x hx
    have offer : jarOffer z.2 s.1 z.1 x = jarOffer z.2 r.1 z.1 x := by
      unfold jarOffer
      rw [dep]
    have old := eq x hx
    change jarSpread z.2 s.1 z.1 x = jarSpread z.2 r.1 z.1 x ∧
      (x ≤ jarNextCut z.2 s.1 s.2 z.1 ↔ x ≤ jarNextCut z.2 r.1 r.2 z.1)
    rw [← nextCut, ← nextCut]
    simp only [jarSpread, JarLeftAfter, JarAccepts, old.1, old.2, offer, left, and_self]
  have bw (z : JarLetter) (s : JarState) (x : ℤ) (far : 4 < |x - z.1|) :
      (back s z).1 x = s.1 x ∧ (x ≤ (back s z).2 ↔ x ≤ s.2) := by
    have out : x - z.1 ∉ readers z.2 := fun hx =>
      far.not_ge (abs_le.mpr (by have := reader _ _ hx; omega))
    change jarSpread z.2 s.1 z.1 x = s.1 x ∧ (x ≤ jarNextCut z.2 s.1 s.2 z.1 ↔ x ≤ s.2)
    rw [← nextCut]
    simp [jarSpread, JarLeftAfter, JarAccepts, jarOffer, out]
  refine ⟨fr, fw, fs, br, bw, ?_, ?_⟩
  · intro z w far s
    have hz : 12 < |z.1 - w.1| := by omega
    have hw : 12 < |w.1 - z.1| := by rw [abs_sub_comm]; exact hz
    have rz := br z (back s w) s fun x hx => bw w s x (apart hz hx)
    have rw' := br w (back s z) s fun x hx => bw z s x (apart hw hx)
    refine ⟨?_, rw'.1, rz.1⟩
    -- Compare both scores and colours, including at unreached sites.
    have same (x : ℤ) : (back (back s z) w).1 x = (back (back s w) z).1 x ∧
        (x ≤ (back (back s z) w).2 ↔ x ≤ (back (back s w) z).2) := by
      by_cases zx : |x - z.1| ≤ 8
      · have f := bw w (back s z) x (apart hz zx)
        have r := rz.2 x zx
        exact ⟨f.1.trans r.1.symm, f.2.trans r.2.symm⟩
      by_cases wx : |x - w.1| ≤ 8
      · have f := bw z (back s w) x (apart hw wx)
        have r := rw'.2 x wx
        exact ⟨r.1.trans f.1.symm, r.2.trans f.2.symm⟩
      have l := bw w (back s z) x (by omega)
      have r := bw z (back s w) x (by omega)
      have a := bw z s x (by omega)
      have b := bw w s x (by omega)
      exact ⟨(l.1.trans a.1).trans (r.1.trans b.1).symm,
        (l.2.trans a.2).trans (r.2.trans b.2).symm⟩
    exact Prod.ext (funext fun x => (same x).1)
      (le_antisymm ((same _).2.mp le_rfl) ((same _).2.mpr le_rfl))
  · intro a s L far near U V split
    -- A distant list preserves the data at every site in the neighbourhood,
    -- regardless of whether the initial cut is known.
    have fixed (W : List JarLetter) (hW : ∀ z ∈ W, 20 < |z.1 - a|) (r : JarState) :
        agree a r (W.foldl back r) := by
      induction W generalizing r with
      | nil => exact fun _ _ => ⟨rfl, Iff.rfl⟩
      | cons z W ih =>
        have dist : 12 < |a - z.1| := by
          rw [abs_sub_comm]
          exact lt_trans (by norm_num) (hW z List.mem_cons_self)
        intro x hx
        have h1 := bw z r x (apart dist hx)
        have h2 := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (back r z) x hx
        exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
    have hs : nearCut a s.2 := by
      rcases near with h | h
      · exact h
      have eq := fixed L far s
      have rev : agree a (L.foldl back s) s :=
        fun x hx => ⟨(eq x hx).1.symm, (eq x hx).2.symm⟩
      rw [← identify a _ _ rev h]
      exact h
    have eu := fixed U (fun z hz => far z (split ▸ List.mem_append_left _ hz)) s
    exact ⟨(identify a _ _ eu hs).symm, fun x hx => (eu x hx).1.symm,
      fun g => (tests a _ _ eu hs g).symm⟩

end TetrominoDeposition.LineVariance.SelectedGain
