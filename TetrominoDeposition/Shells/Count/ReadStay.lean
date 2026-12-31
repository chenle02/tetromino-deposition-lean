/-
Le Chen. Confined constant-site histories between arbitrary layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadWindow
public import TetrominoDeposition.Shells.Interior.CertFill
public import TetrominoDeposition.Shells.Selected.StayPositions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (splice_restrict splice_two)
open Interior (time_mono Loose)

variable {a b c : Layer} {X : AxisZ} {J : Set ℤ} {i j k : ℤ} {p q : History}

private lemma read_nonneg (hp : p.Valid X none) : 0 ≤ p.reward := by
  apply List.sum_nonneg
  intro n hn
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
  have ha := (hp.2.2.2.2.1 d hd).1
  obtain ⟨u,z,m⟩ := d
  cases z with
  | none => exact le_rfl
  | some z =>
    change 0 ≤ Graphical.weight (Cell.cell z.2) 0 m
    rw [(Cell.cell_data z.2).2.2 m ha]
    split <;> simp

lemma read_stay (hx : RegularAxis X) (hc : Cutting X)
    (ha : IsLayer none a) (hb : IsLayer none b) (hab : a ≤ b) (hi : i ∈ J) :
    ∃ p, Endpoints X none a b i i p ∧ p.Confined none J ∧ 0 ≤ p.reward := by
  let l := time a - 1
  let r := time b + 1
  have hl : before l ≤ a := window_start (sub_le_self _ zero_le_one)
  have hr : b ≤ after r := window_stop (le_add_of_nonneg_right zero_le_one)
  let w : History := ⟨before l,after r,i,[]⟩
  have hw : Loose X l r w := ⟨rfl,rfl,.nil,fun _ h => by cases h⟩
  obtain ⟨p,hp,_,hs,_⟩ := hw.fill hx (by unfold l r; linarith [time_mono hab])
  have hu : p.Within a b := ⟨hp.2.1.trans_le hl,hab,hr.trans_eq hp.2.2.symm⟩
  obtain ⟨h,h₁,h₂⟩ := splice_restrict hc hp.1 ha hb hu
  have he (d) : p.site d = i := by rw [hs]; rfl
  refine ⟨_,⟨h,h₁.trans (he _),h₂.trans (he _)⟩,?_,read_nonneg h.1⟩
  intro d hd
  rw [(hc.1 p _ hp.1 a b ha hb hu).2 d hd.2,he]
  exact hi

lemma read_join (hc : Cutting X) (hp : Endpoints X none a b i j p)
    (hq : Endpoints X none b c j k q) (hf : p.Confined none J) (hg : q.Confined none J) :
    Endpoints X none a c i k (p.join q) ∧ (p.join q).Confined none J := by
  have h := hp.2.2.trans hq.2.1.symm
  obtain ⟨hv,he⟩ := splice_two hc hp.1 hq.1 h
  obtain ⟨hs,ht⟩ := Selected.joined_sites hc hp.1 hq.1 h
  refine ⟨⟨hv,hp.2.1,he.trans hq.2.2⟩,fun d hd => ?_⟩
  have hl := hv.2.1.symm.trans_le hd.2.1
  have hr := hd.2.2.trans_eq hv.2.2
  rcases le_total d b with h₁|h₁
  · rw [hs _ ⟨hl,h₁⟩]
    exact hf _ ⟨hd.1,hp.1.2.1.trans_le hl,h₁.trans_eq hp.1.2.2.symm⟩
  · rw [ht _ ⟨h₁,hr⟩]
    exact hg _ ⟨hd.1,hq.1.2.1.trans_le h₁,hr.trans_eq hq.1.2.2.symm⟩

end TetrominoDeposition.Shells.Count
