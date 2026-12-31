/-
Le Chen. Every translated entry is due, and no required entry is omitted. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.PanelShift.Launches

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PanelShift

open Cell (AxisZ)
open Diameter (panel)

variable {X Y : AxisZ} {a b t r : ℝ} {p : History}

lemma carry_correct (hr : a+r = b)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) z)
    (hp : panel a t X p) :
    ∀ d ∈ (carry r p).steps, d.Allowed ∧ d.post ≤ (carry r p).last ∧
      ∃ x, (carry r p).first ≤ x ∧ Required Y none ((carry r p).site x) x d.post d.tag := by
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨hok,hu,x,hl,hx⟩ := hp.1.2.2.2.2.1 c hc
  refine ⟨hok,slide_le.mpr hu,slide r x,slide_le.mpr hl,?_⟩
  rw [carry_site]
  exact carry_required hr h (hp.2.1.symm.trans_le hl) (hu.trans_eq hp.2.2) hx

lemma carry_complete (hr : a+r = b)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (b+s) z)
    (hp : panel a t X p) :
    ∀ x y z, (carry r p).first ≤ x → y ≤ (carry r p).last →
      Required Y none ((carry r p).site x) x y z →
      ∃ d ∈ (carry r p).steps, d.post = y ∧ d.tag = z := by
  intro x y z hx hy hrq
  have hf : (carry r p).first = before b := by
    change slide r p.first = _
    rw [hp.2.1,slide_before,hr]
  have hl : (carry r p).last = before (b+t) := by
    change slide r p.last = _
    rw [hp.2.2,carry_last,hr]
  have hneg : b + -r = a := by rw [← hr,add_neg_cancel_right]
  have hback := carry_required hneg (fun s hs z => (h s hs z).symm)
    (hf.symm.trans_le hx) (hy.trans_eq hl) hrq
  have he : (carry r p).site x = p.site (slide (-r) x) := by
    rw [← carry_site r p,slide_undo]
  rw [he] at hback
  obtain ⟨d,hd,hy',hz⟩ :=
    hp.1.2.2.2.2.2 _ _ z (lower_pull hx) (upper_pull hy) hback
  refine ⟨entry r d,List.mem_map.mpr ⟨d,hd,rfl⟩,?_,hz⟩
  change slide r d.post = y
  rw [hy',slide_undo]

end TetrominoDeposition.Shells.PanelShift
