/- Le Chen. U7 candidate. Export conditional only on the two U6 targets. In fixing the scale from
the mean change in height at constant drift, we follow the draft KPZ scaling for ballistic
deposition directed by James Stephens, which credits the use of a second derivative in the slope to
A conditional mean test for the directed landscape, an FPP-fluctuations manuscript. -/
module

public import TetrominoDeposition.Goe.CandidateMeanIdentificationTarget
import TetrominoDeposition.Goe.CandidateMeanEstimates
import TetrominoDeposition.Goe.CandidateMeanCovariance
import TetrominoDeposition.Goe.CandidateMeanResponse
import TetrominoDeposition.Goe.CandidateMeanTilt
import TetrominoDeposition.Goe.CandidateMeanIdentification
import TetrominoDeposition.Goe.Line.Drift
import TetrominoDeposition.Goe.Supply.SiteMean

public section

namespace TetrominoDeposition.Goe.FlatTransfer

theorem candidateMeanOfDrift : CandidateMeanOfDrift := by
  intro stepTail drift α hα v D Λ hv hs hr hD hΛ T _ μ _ N A hm n hn hn' dyad Ω _ P _ K hK hl e
  obtain ⟨h,hh,hd⟩ := dyad
  have short := dyadicResponse dyadicEstimates covarianceConvergence α hα v D Λ hv hs hr hD hΛ
    T μ N A hm n hn hn' h hh hd Ω P K hK hl e
  obtain ⟨tail,out⟩ := stepTail Ω P (stepsOf K) D (fun t _ => Supply.steps_meas e t)
    (fun _ ht => Supply.steps_cont e ht) e.strip
  exact identifyCurrent Line.lineDrift evenTiltEstimate Ω P K D Λ h hD hΛ hh hK e tail out
    (drift Ω P K D hD e).2 short

end TetrominoDeposition.Goe.FlatTransfer
