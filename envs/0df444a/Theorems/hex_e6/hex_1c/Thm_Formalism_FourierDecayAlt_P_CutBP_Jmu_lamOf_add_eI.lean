-- Prove2me | Theorems.hex_e6.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_lamOf_add_eI
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.lamOf_add_eI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:39:54.023593+00:00
-- url     : https://prove2.me/theorems/e61cb3db-e9c2-541a-8ea5-6001075c0919
-- title:
--   Jmu: lam Of add e I
-- statement:
--   The Jmu construction uses the lam Of add e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DegreeBoundOfHolomorphicContinuation.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DegreeBoundOfHolomorphicContinuation.lean#L27-L31

import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Definitions.hex_1c.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuHC
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.lamOf_add_eI {n : ℕ} (sh : ℝ) (μ : Fin n → ℤ) (I : Finset (Fin n)) :
    lamOf sh (μ + LatticeNorms.eI I) = fun i => lamOf sh μ i + if i ∈ I then 1 else 0 := by sorry
