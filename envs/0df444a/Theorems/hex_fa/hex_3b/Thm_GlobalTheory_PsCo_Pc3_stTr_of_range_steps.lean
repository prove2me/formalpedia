-- Prove2me | Theorems.hex_fa.hex_3b.Thm_GlobalTheory_PsCo_Pc3_stTr_of_range_steps
-- name    : GlobalTheory.PsCo.Pc3.stTr_of_range_steps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:45:03.725474+00:00
-- url     : https://prove2.me/theorems/fa3be5dc-48cb-5a7a-a520-394ef6861541
-- title:
--   Pc3: st Tr of range steps
-- statement:
--   The Pc3 construction uses the st Tr of range steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerIntegralEq.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerIntegralEq.lean#L27-L42

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
import Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3

theorem GlobalTheory.PsCo.Pc3.stTr_of_range_steps (hF : UFin) (hS : RangeShape) (hK : RangeK) (hT : TraceSum) : StTr := by sorry
