/-
Le Chen. The interval and separation alternatives at a fixed cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Choice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

variable {C : Choice D}

lemma at_cut (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J)
    (h : CutReady D C M s d J H) (hc : c ∈ Icc (before a) (after (a+s*M)))
    (hl : IsLayer none c) (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M)))
    (r : Fin n → ℝ) (floor : Option ℝ)
    (ho : D.law.real {ω | Uncontrolled D.S D.v a s M d l r (D.read ω)} ≤ M^(-loss J)) :
    D.law.real {ω | CutEvent D.S a s M d c l r floor (D.read ω)} ≤
      (1+24/C.p)*M^(-cutExponent D.S d) := by
  obtain ⟨_,he,he',_⟩ := power_pos D.physical hd
  obtain ⟨u,hF⟩ := assemble_ready D h.allow.base h.threshold hd hJ C.Z_ge h.power a C.K c hc hl
  let F := assemble D.S D.v a M s d J C.K u c
  have ht : C.t₀ ≤ F.t := h.scale.trans h.power.long
  obtain ⟨htest,hr⟩ := C.supply F rfl rfl rfl ht
  have hstart := assemble_start D h.allow.base h.threshold hd hJ h.power h.distance hfit
    (a := a) (K := C.K) (u := u) (c := c) r
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hp := mul_pos hm (Real.rpow_pos_of_pos h.positive (-cutExponent D.S d))
  have hscore := Frame.finite_bound D hF htest h.power.wide C.p_pos C.N_pos
    C.sep l r floor hstart hp
  have hb := Frame.bad_le D (f := l.price r) hr ho
  exact hscore.trans (Frame.paid hF hJ C.N_pos he he' h.allow C.p_pos rfl h.power.large
    h.power.count h.power.tail measureReal_nonneg hb)

lemma start_layer (a : ℝ) {T : ℝ} (hT : 0 < T) :
    before a ∈ Icc (before a) (after (a+T)) :=
  ⟨le_rfl,Prod.Lex.le_iff.mpr (.inl (lt_add_of_pos_right a hT))⟩

end TetrominoDeposition.Shells.Diameter
