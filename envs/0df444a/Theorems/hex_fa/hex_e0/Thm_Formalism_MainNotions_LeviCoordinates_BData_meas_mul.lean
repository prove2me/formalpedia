-- Prove2me | Theorems.hex_fa.hex_e0.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_mul
-- name    : Formalism.MainNotions.LeviCoordinates.BData.meas_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:23.399458+00:00
-- url     : https://prove2.me/theorems/fae07b4c-8e31-5080-9e13-c21d1c8627b2
-- title:
--   BData: meas mul
-- statement:
--   The BData construction uses the meas mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LowestProjectionAllOfAdmitted.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LowestProjectionAllOfAdmitted.lean#L15-L23

import Definitions.hex_c1.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfReduced
import Definitions.hex_81.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LowestProjectionAllOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable {X : BData}

theorem Formalism.MainNotions.LeviCoordinates.BData.meas_mul : Measurable fun p : Formalism.QuantumDeterminants.Mt X.k X.r × Formalism.QuantumDeterminants.Mt X.k X.r =>
    Formalism.QuantumDeterminants.lmulM (Matrix.of p.1) p.2 := by sorry
