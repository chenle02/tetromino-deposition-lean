/-
Le Chen. The two contenders use one maximum and one common layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Diameter.Prices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

variable {c : Layer} {p : History} {X : AxisZ} {f : Price}

lemma contender_slab (h : Contender (slab a T X) f b p) : slab a T X p :=
  let ⟨_,⟨_,_,_,h',_⟩,_⟩ := h
  h'.1

lemma slab_on (h : slab a T X p) : p.On none c ↔
    IsLayer none c ∧ c ∈ Icc (before a) (after (a+T)) := by
  rw [History.On,h.2.1,h.2.2]

lemma wide_at_iff {r : Fin m → ℝ} :
    WideAt a T b w c l r X ↔
    (IsLayer none c ∧ c ∈ Icc (before a) (after (a+T))) ∧
    ∃ s : ℝ, Maximum (slab a T X) (l.price r) ↑s ∧
      ∃ p u, Scores (slab a T X) (l.price r) p u ∧ s-u ≤ b ∧
      ∃ q v, Scores (slab a T X) (l.price r) q v ∧ s-v ≤ b ∧
        w < |(p.site c : ℝ) - q.site c| := by
  constructor
  · rintro ⟨p,q,hp,hq,hc,_,hw⟩
    obtain ⟨_,⟨s,u,hm,hp,rfl⟩,hu⟩ := hp
    obtain ⟨v,hq,hv⟩ := (contender_at hm).mp hq
    exact ⟨(slab_on hp.1).mp hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
  · rintro ⟨hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
    exact ⟨p,q,(contender_at hm).mpr ⟨u,hp,hu⟩,(contender_at hm).mpr ⟨v,hq,hv⟩,
      (slab_on hp.1).mpr hc,(slab_on hq.1).mpr hc,hw⟩

lemma wide_probe_iff (hX : RegularAxis X) {r : Fin m → ℝ} :
    Wide a T b w l r X ↔
      ∃ j, WideAt a T b w (probe (before a) (after (a+T)) j X) l r X := by
  constructor
  · rintro ⟨c,p,q,hp,hq,hc,_,hw⟩
    have h₁ := contender_slab hp
    have h₂ := contender_slab hq
    have hd := (slab_on h₁).mp hc
    obtain ⟨j,hj,h₃,h₄,he,he'⟩ := probe_pair hX h₁.1 h₂.1 (.inl rfl) hd.2.1 (after (a+T))
    exact ⟨j,p,q,hp,hq,(slab_on h₁).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,
      (slab_on h₂).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,by rwa [he,he']⟩
  · exact fun ⟨_,h⟩ => ⟨_,h⟩

end TetrominoDeposition.Shells.Diameter
