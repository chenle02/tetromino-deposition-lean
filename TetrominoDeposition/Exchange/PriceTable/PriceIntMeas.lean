/-
Le Chen. Joint real models for priceInt and measurable set for priceSet.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.JointGVal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

structure RealMod {X : Type*} [MeasurableSpace X] (S : Set X) (f : X → ℝ) where
  val : X → ℝ
  meas : Measurable val
  eq : ∀ x ∈ S, f x = val x

namespace RealMod

variable {X : Type*} [MeasurableSpace X] {S : Set X}

def ofWb {F : X → WithBot ℝ} (w : WbMeas S F) :
    RealMod S (fun x => WithBot.unbotD 0 (F x)) where
  val := w.valR
  meas := w.val_meas
  eq := w.val_eq

def congr {f g : X → ℝ} (hf : RealMod S f) (hfg : ∀ x ∈ S, f x = g x) :
    RealMod S g where
  val := hf.val
  meas := hf.meas
  eq := fun x hx => (hfg x hx).symm.trans (hf.eq x hx)

def constR (c : ℝ) : RealMod S (fun _ => c) where
  val := fun _ => c
  meas := measurable_const
  eq := fun _ _ => rfl

def addR {f g : X → ℝ} (hf : RealMod S f) (hg : RealMod S g) :
    RealMod S (fun x => f x + g x) where
  val := fun x => hf.val x + hg.val x
  meas := hf.meas.add hg.meas
  eq := by intro x hx; rw [hf.eq x hx, hg.eq x hx]

def subR {f g : X → ℝ} (hf : RealMod S f) (hg : RealMod S g) :
    RealMod S (fun x => f x - g x) where
  val := fun x => hf.val x - hg.val x
  meas := hf.meas.sub hg.meas
  eq := by intro x hx; rw [hf.eq x hx, hg.eq x hx]

def minR {f g : X → ℝ} (hf : RealMod S f) (hg : RealMod S g) :
    RealMod S (fun x => min (f x) (g x)) where
  val := fun x => min (hf.val x) (hg.val x)
  meas := hf.meas.min hg.meas
  eq := by intro x hx; rw [hf.eq x hx, hg.eq x hx]

def maxR {f g : X → ℝ} (hf : RealMod S f) (hg : RealMod S g) :
    RealMod S (fun x => max (f x) (g x)) where
  val := fun x => max (hf.val x) (hg.val x)
  meas := hf.meas.max hg.meas
  eq := by intro x hx; rw [hf.eq x hx, hg.eq x hx]

def iteR {C : Set X} (hC : MeasurableSet C) {f g : X → ℝ}
    (hf : RealMod S f) (hg : RealMod S g) :
    RealMod S (fun x => if x ∈ C then f x else g x) where
  val := fun x => if x ∈ C then hf.val x else hg.val x
  meas := Measurable.ite hC hf.meas hg.meas
  eq := by
    intro x hx
    by_cases hc : x ∈ C <;> simp [hc, hf.eq x hx, hg.eq x hx]

end RealMod

section JointPrice

variable {X : Type*} [MeasurableSpace X] {N : X → Counts} {B : X → Bits}
    {rfun bpf : X → ℝ} {ofn : X → Cut} {hor : Time} {l : Ordered.Offers} {S : Set X}

def uW_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    WbMeas S (fun x => PriceSample.fArr (N x) (B x) (Real.toNNReal (rfun x)) hor l
      (bpf x) (ofn x).2) :=
  WbMeas.compInt (fun x => (ofn x).2) (measurable_snd.comp hofn)
    (fun k : ℤ => fArrJ hN hB hrfun hor horReal hhor hhr0 l hbpf k hS hg)

def wW_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    WbMeas S (fun x => PriceSample.fArr (N x) (B x) (Real.toNNReal (rfun x)) hor l
      (bpf x) ((ofn x).2 + 1)) :=
  WbMeas.compInt (fun x => (ofn x).2 + 1) ((measurable_snd.comp hofn).add_const 1)
    (fun k : ℤ => fArrJ hN hB hrfun hor horReal hhor hhr0 l hbpf k hS hg)

def hA_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    WbMeas S (fun x => PriceSample.hMax (N x) (B x) (Real.toNNReal (rfun x))
      (PriceSample.czVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x))) := by
  have uw := RealMod.ofWb (uW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have ww := RealMod.ofWb (wW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hC : MeasurableSet {x | uw.val x > ww.val x} :=
    measurableSet_lt ww.meas uw.meas
  have hkf : Measurable (fun x => if uw.val x > ww.val x then (ofn x).2 + 1 else (ofn x).2) :=
    Measurable.ite hC ((measurable_snd.comp hofn).add_const 1) (measurable_snd.comp hofn)
  have base := WbMeas.compInt
    (fun x => if uw.val x > ww.val x then (ofn x).2 + 1 else (ofn x).2) hkf
    (fun k : ℤ => hMaxJ hN hB hrfun k hS hg)
  apply WbMeas.congr base
  intro x hx
  have hueq := uw.eq x hx
  have weq := ww.eq x hx
  simp only [PriceSample.czVal]
  have hu' : PriceSample.uVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) =
      uw.val x := hueq
  have hw' : PriceSample.wVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) =
      ww.val x := weq
  rw [hu', hw']

def hB_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    WbMeas S (fun x => PriceSample.hMax (N x) (B x) (Real.toNNReal (rfun x))
      (PriceSample.cz1Val (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x))) := by
  have uw := RealMod.ofWb (uW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have ww := RealMod.ofWb (wW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hC : MeasurableSet {x | uw.val x > ww.val x} :=
    measurableSet_lt ww.meas uw.meas
  have hkf : Measurable (fun x => if uw.val x > ww.val x then (ofn x).2 else (ofn x).2 - 1) :=
    Measurable.ite hC (measurable_snd.comp hofn) ((measurable_snd.comp hofn).sub_const 1)
  have base := WbMeas.compInt
    (fun x => if uw.val x > ww.val x then (ofn x).2 else (ofn x).2 - 1) hkf
    (fun k : ℤ => hMaxJ hN hB hrfun k hS hg)
  apply WbMeas.congr base
  intro x hx
  have hueq := uw.eq x hx
  have weq := ww.eq x hx
  simp only [PriceSample.cz1Val]
  have hu' : PriceSample.uVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) =
      uw.val x := hueq
  have hw' : PriceSample.wVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) =
      ww.val x := weq
  rw [hu', hw']

def gA_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    RealMod S (fun x => PriceSample.gVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (bpf x) (ofn x).2) := by
  have gW := WbMeas.compInt (fun x => (ofn x).2) (measurable_snd.comp hofn)
    (fun k : ℤ => gValBotJ hN hB hrfun hbpf hor horReal hhor hhr0 l k hS hg)
  exact (RealMod.ofWb (WbMeas.congr gW (fun x _ => rfl))).congr (fun x _ => rfl)

def gB_model (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    RealMod S (fun x => PriceSample.gVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (bpf x)
      ((ofn x).2 + 1)) := by
  have gW := WbMeas.compInt (fun x => (ofn x).2 + 1) ((measurable_snd.comp hofn).add_const 1)
    (fun k : ℤ => gValBotJ hN hB hrfun hbpf hor horReal hhor hhr0 l k hS hg)
  exact (RealMod.ofWb (WbMeas.congr gW (fun x _ => rfl))).congr (fun x _ => rfl)

def priceIntMod (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    RealMod S (fun x => PriceSample.priceInt (N x) (B x) (Real.toNNReal (rfun x)) hor l
      (ofn x) (bpf x)) := by
  have uR := RealMod.ofWb (uW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have wR := RealMod.ofWb (wW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hAR := RealMod.ofWb (hA_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have hBR := RealMod.ofWb (hB_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have gAR := gA_model hN hB hrfun hbpf hofn hor horReal hhor hhr0 l hS hg
  have gBR := gB_model hN hB hrfun hbpf hofn hor horReal hhor hhr0 l hS hg
  have uR' : RealMod S (fun x => PriceSample.uVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x)) :=
    uR.congr (fun x _ => rfl)
  have wR' : RealMod S (fun x => PriceSample.wVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x)) :=
    wR.congr (fun x _ => rfl)
  have hAR' : RealMod S (fun x => WithBot.unbotD 0 (PriceSample.hMax (N x) (B x)
      (Real.toNNReal (rfun x)) (PriceSample.czVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x)))) :=
    hAR.congr (fun x _ => rfl)
  have hBR' : RealMod S (fun x => WithBot.unbotD 0 (PriceSample.hMax (N x) (B x)
      (Real.toNNReal (rfun x)) (PriceSample.cz1Val (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x)))) :=
    hBR.congr (fun x _ => rfl)
  have e1 := RealMod.subR (RealMod.addR (RealMod.minR uR' wR') hAR') gAR
  have e2 := RealMod.subR (RealMod.addR (RealMod.minR uR' wR') hBR') gBR
  have m1 := RealMod.maxR e1 (RealMod.constR 0)
  have m2 := RealMod.maxR e2 (RealMod.constR 0)
  exact (RealMod.addR m1 m2).congr (fun x _ => by simp only [PriceSample.priceInt])

lemma priceSet_measJ (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hbpf : Measurable bpf) (hofn : Measurable ofn) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    MeasurableSet {x | x ∈ S ∧ (bpf x ∈ PriceSample.priceSet (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x))} := by
  have hz : Measurable (fun x => (ofn x).2) := measurable_snd.comp hofn
  have dAz : WbMeas S (fun x => PriceSample.dA (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x).2) :=
    WbMeas.compInt (fun x => (ofn x).2) hz
      (fun k : ℤ => dAJ hN hB hrfun hor horReal hhor hhr0 l k hS hg)
  have dAz1 : WbMeas S (fun x => PriceSample.dA (N x) (B x) (Real.toNNReal (rfun x)) hor l ((ofn x).2 + 1)) :=
    WbMeas.compInt (fun x => (ofn x).2 + 1) (hz.add_const 1)
      (fun k : ℤ => dAJ hN hB hrfun hor horReal hhor hhr0 l k hS hg)
  have dJz : WbMeas S (fun x => PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x).2) :=
    WbMeas.compInt (fun x => (ofn x).2) hz
      (fun k : ℤ => dJJ hN hB hrfun hor horReal hhor hhr0 l k hS hg)
  have dJz1 : WbMeas S (fun x => PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l ((ofn x).2 + 1)) :=
    WbMeas.compInt (fun x => (ofn x).2 + 1) (hz.add_const 1)
      (fun k : ℤ => dJJ hN hB hrfun hor horReal hhor hhr0 l k hS hg)
  have dJzbp : WbMeas S (fun x => PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x).2 +
      (bpf x : WithBot ℝ)) := WbMeas.addW dJz (WbMeas.constFun hbpf)
  have dJz1bp : WbMeas S (fun x => PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l ((ofn x).2 + 1) +
      (bpf x : WithBot ℝ)) := WbMeas.addW dJz1 (WbMeas.constFun hbpf)
  have uR := RealMod.ofWb (uW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have wR := RealMod.ofWb (wW_model (l := l) hN hB hrfun hbpf hofn horReal hhor hhr0 hS hg)
  have m1 := WbMeas.ltMeas hS dJzbp dAz
  have m2 := WbMeas.ltMeas hS dAz1 dJz1bp
  have m3 : MeasurableSet {x | x ∈ S ∧ uR.val x ≠ wR.val x} :=
    by
      have he : {x | x ∈ S ∧ uR.val x ≠ wR.val x} =
          S ∩ {x | uR.val x = wR.val x}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      rw [he]
      exact hS.inter (measurableSet_eq_fun uR.meas wR.meas).compl
  have heq : {x | x ∈ S ∧ (bpf x ∈ PriceSample.priceSet (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x))} =
      {x | x ∈ S ∧ PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x).2 +
          (bpf x : WithBot ℝ) < PriceSample.dA (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x).2} ∩
      ({x | x ∈ S ∧ PriceSample.dA (N x) (B x) (Real.toNNReal (rfun x)) hor l ((ofn x).2 + 1) <
          PriceSample.dJ (N x) (B x) (Real.toNNReal (rfun x)) hor l ((ofn x).2 + 1) + (bpf x : WithBot ℝ)} ∩
        {x | x ∈ S ∧ uR.val x ≠ wR.val x}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, PriceSample.priceSet]
    by_cases hx : x ∈ S
    · have hueq : uR.val x = PriceSample.uVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) :=
        (uR.eq x hx).symm
      have weq : wR.val x = PriceSample.wVal (N x) (B x) (Real.toNNReal (rfun x)) hor l (ofn x) (bpf x) :=
        (wR.eq x hx).symm
      simp [hx, hueq, weq]
    · simp [hx]
  rw [heq]
  exact m1.inter (m2.inter m3)

end JointPrice

end TetrominoDeposition.Exchange.PriceTable
