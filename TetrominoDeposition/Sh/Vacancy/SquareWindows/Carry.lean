/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyWindowsTarget
public import TetrominoDeposition.Sh.Vacancy.Closure
public import TetrominoDeposition.Shells.Interior.SpatialPath
public import TetrominoDeposition.Shells.PanelShift.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

open PanelShift Interior

variable {s t : Trial} {V : Windows} {a b : Layer} {p : History}

lemma place_le (s : Trial) {x y : Layer} : s.place x ≤ s.place y ↔ x ≤ y := by
  simpa only [Trial.place,sub_eq_add_neg,slide] using
    (slide_le (r := -(s.rest : ℝ)) (x := x) (y := y))

lemma place_layer (s : Trial) {x : Layer} (h : IsLayer none x) : IsLayer none (s.place x) := by
  rcases h with h|h|h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr (.inl rfl)
  exact (h.1 rfl).elim

lemma place_cut (hs : s.Valid) : s.place (after 0) = face s.T s.o.1.toNNReal := by
  rw [face, ite_eq_right (Real.toNNReal_pos.mpr hs.2.2.1).ne']
  simp [Trial.place,Trial.rest,after,time,post]

lemma place_before (s : Trial) (u : Time) :
    s.place (Shells.before (↑s.rest - (u : ℝ))) = pre u := by
  simp [Trial.place,Shells.before,time,pre]

lemma place_after (s : Trial) (u : Time) :
    s.place (after (↑s.rest - (u : ℝ))) = post u := by
  simp [Trial.place,after,time,post]

lemma time_faces (s : Trial) (r : ℝ) (hr : s.place (after r) ≤ post 0) :
    s.place (Shells.before r) = pre ((s.rest : ℝ) - r).toNNReal ∧
      s.place (after r) = post ((s.rest : ℝ) - r).toNNReal := by
  have h : r - (s.rest : ℝ) ≤ -((0 : Time) : ℝ) := Prod.Lex.monotone_fst _ _ hr
  have e : r - (s.rest : ℝ) = -(((s.rest : ℝ) - r).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (by simp only [NNReal.coe_zero] at h; linarith)]
    ring
  simp only [Trial.place,Shells.before,after,time,pre,post,ofLex_toLex,e,and_self]

def dt (s t : Trial) : ℝ := (s.rest : ℝ) - t.rest
def dz (s t : Trial) : ℤ := s.o.2 - t.o.2
def move (s t : Trial) (p : History) := carry (dt s t) (shiftPath (dz s t) p)

lemma offset (s t : Trial) (c : Layer) :
    slide (dt s t) (s.place c) = t.place c := by
  simp [slide,Trial.place,time,dt,sub_eq_add_neg,add_assoc]

lemma move_site (s t : Trial) (p : History) (c : Layer) :
    (move s t p).site (t.place c) = p.site (s.place c) - dz s t := by
  rw [move,← offset s t,carry_site,shift_site]

lemma move_finish (s t : Trial) (p : History) :
    (move s t p).finish = p.finish - dz s t := by
  exact (carry_site (dt s t) (shiftPath (dz s t) p) p.last).trans (shift_finish _ _)

lemma move_pay (s t : Trial) (p : History) : pay (move s t p) = pay p := by
  simp [move,pay,carry,shiftPath]

/-- Test a launch only if both faces lie in the interval being copied. -/
lemma move_path (hs : s.Valid) (ht : t.Valid) (hV : V.Agree s t)
    (ha : IsLayer none a) (hb : IsLayer none b) (al : V.lo ≤ a) (bh : b ≤ V.hi)
    (hsb : s.place b ≤ post 0) (htb : t.place b ≤ post 0)
    (hp : path s.n (s.place a) (s.place b) p)
    (hr : ∀ c, IsLayer none c → a ≤ c → c ≤ b →
      (time c,p.site (s.place c) - s.o.2) ∈ V.region) :
    path t.n (t.place a) (t.place b) (move s t p) := by
  have h₀ : (move s t p).first = t.place a := by
    change slide (dt s t) p.first = _
    rw [hp.2.1,offset]
  have h₁ : (move s t p).last = t.place b := by
    change slide (dt s t) p.last = _
    rw [hp.2.2,offset]
  have ab := (place_le s).mp (hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2))
  have eq (r : ℝ) (l : a ≤ Shells.before r) (u : after r ≤ b) :
      ring s.n (p.site (s.place (Shells.before r))) ((s.rest : ℝ)-r).toNNReal ↔
      ring t.n ((move s t p).site (t.place (Shells.before r))) ((t.rest : ℝ)-r).toNNReal := by
    have h := hV.1 r _ (al.trans l) (u.trans bh)
      (hr (Shells.before r) (.inl rfl) l
        ((show Shells.before r ≤ after r from Prod.Lex.toLex_le_toLex.mpr
          (.inr ⟨rfl,show (0 : Fin 3) ≤ 2 by decide⟩)).trans u))
    unfold Trial.launchAt at h
    rw [move_site,dz]
    rw [show s.o.2 + (p.site (s.place (Shells.before r)) - s.o.2) =
        p.site (s.place (Shells.before r)) by omega,
      show t.o.2 + (p.site (s.place (Shells.before r)) - s.o.2) =
        p.site (s.place (Shells.before r)) - (s.o.2 - t.o.2) by omega] at h
    exact h
  refine ⟨⟨h₀.symm ▸ place_layer t ha,h₁.symm ▸ place_layer t hb,
    h₀.trans_le (((place_le t).mpr ab).trans_eq h₁.symm),
    carry_ordered _ (hp.1.2.2.2.1.map (shiftDecision _) (fun _ _ h => h)),?_,?_⟩,h₀,h₁⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,hl,hu,hx,hpost,htag⟩ :=
      step_info hs.1.1 ⟨place_layer s ha,place_layer s hb,(place_le s).mpr ab,hsb⟩ hp hf
    let r := (s.rest : ℝ) - u
    rw [← place_before s u] at hl hx htag
    rw [← place_after s u] at hu hpost
    have l := (place_le s).mp hl
    have k := (place_le s).mp hu
    have heq : (entry (dt s t) (shiftDecision (dz s t) f)).post = t.place (after r) := by
      change slide _ f.post = _
      rw [hpost,offset]
    have upper := ((place_le t).mpr k).trans htb
    have hx' := (eq r l k).mp (by simpa [r] using hx)
    obtain ⟨ec,ed⟩ := time_faces t r upper
    refine ⟨(shift_allowed _ _).mpr (hp.1.2.2.2.2.1 f hf).1,
      heq.trans_le (((place_le t).mpr k).trans_eq h₁.symm),t.place (Shells.before r),
      h₀.trans_le ((place_le t).mpr l),(required ht.1.1 (heq.trans_le upper)).mpr
        ⟨_,hx',ec,heq.trans ed,?_⟩⟩
    simp only [entry,shiftDecision,htag,Option.map_some,move_site,r]
  · intro x y z hl hu hx
    rw [h₀] at hl
    rw [h₁] at hu
    obtain ⟨u,hur,rfl,rfl,rfl⟩ := (required ht.1.1 (hu.trans htb)).mp hx
    let r := (t.rest : ℝ) - u
    rw [← place_before t u] at hl hur ⊢
    rw [← place_after t u] at hu ⊢
    have l := (place_le t).mp hl
    have k := (place_le t).mp hu
    have hx' := (eq r l k).mpr (by simpa [r] using hur)
    have upper := ((place_le s).mpr k).trans hsb
    obtain ⟨ec,ed⟩ := time_faces s r upper
    obtain ⟨f,hf,hpost,htag⟩ := hp.1.2.2.2.2.2 _ _ _
      (hp.2.1.trans_le ((place_le s).mpr l)) (((place_le s).mpr k).trans_eq hp.2.2.symm)
      ((required hs.1.1 upper).mpr ⟨_,hx',ec,ed,rfl⟩)
    refine ⟨entry (dt s t) (shiftDecision (dz s t) f),
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,rfl⟩,?_,?_⟩
    · change slide _ f.post = _
      rw [hpost,offset]
    simp only [entry,shiftDecision,htag,Option.map_some,move_site]

end TetrominoDeposition.Sh.Vacancy.SquareWindows
