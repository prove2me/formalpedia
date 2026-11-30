-- Prove2me | Theorems.hex_f0.hex_9c.Thm_GlobalTheory_CoefProjector_opE_pi_opE
-- name    : GlobalTheory.CoefProjector.opE_pi_opE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:48:28.705872+00:00
-- url     : https://prove2.me/theorems/f09c1d4f-7d50-57c3-871f-5d8ad997264e
-- title:
--   Coef Projector: op E pi op E
-- statement:
--   The Coef Projector construction uses the op E pi op E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorOfIntegrableDiscreteSeriesCoefficient.lean#L87-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorOfIntegrableDiscreteSeriesCoefficient.lean#L87-L116

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_66.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolariseIntegral
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbedding
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial MeasureTheory GlobalTheory.FockTensor
noncomputable section
open GlobalTheory GlobalTheory.CoefProjector
variable {p q : ℕ} {T : GrpData p q}

theorem GlobalTheory.CoefProjector.opE_pi_opE (D : DSRep T) (v : D.HK.V) (hi : Integrable (eFun D v) T.haar) (πU : URep T)
    (x : T.G) (y : πU.H) :
    opE T πU.π (eFun D v) (πU.π x (opE T πU.π (eFun D v) y)) =
      mcoef D v x • opE T πU.π (eFun D v) y := by sorry
