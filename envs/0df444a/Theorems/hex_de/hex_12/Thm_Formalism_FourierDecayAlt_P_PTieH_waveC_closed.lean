-- Prove2me | Theorems.hex_de.hex_12.Thm_Formalism_FourierDecayAlt_P_PTieH_waveC_closed
-- name    : Formalism.FourierDecayAlt.P.PTieH.waveC_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:31.729312+00:00
-- url     : https://prove2.me/theorems/de123a96-5484-5363-8605-a14f7abd875d
-- title:
--   PTie H: wave C closed
-- statement:
--   The PTie H construction uses the wave C closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L28-L36

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r}
  {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem Formalism.FourierDecayAlt.P.PTieH.waveC_closed (l : Fin P.r) (hl : l.val = 0) {w : List (Wd.Letter ℂ S)} (hw : WordOK P z z' π π' st l0 w)
    {s : ℂ} {Wv Wv' : Module.End ℂ (RadSp P.k P.r z z' π π')} (hW : multiplicationOperator Wv (fun c' _ => fsv s (c' l)))
    (hW' : multiplicationOperator Wv' (fun c' _ => fsv (-s) (c' l))) (a b : Wd.Ix S) :
    ∀ Ψ ∈ herKc S P z z' π π' L st l0 Bs 0, (Wd.Vw (mkP Wv Wv') s w a b).1 Ψ ∈ herKc S P z z' π π' L st l0 Bs 0 := by sorry
