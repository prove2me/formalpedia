-- Prove2me | Theorems.hex_f8.hex_d5.Thm_GlobalTheory_UnitVectorPerpCompare_unitVectorPerp_iff
-- name    : GlobalTheory.UnitVectorPerpCompare.unitVectorPerp_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:58:35.642508+00:00
-- url     : https://prove2.me/theorems/f8d55ec0-d591-5a0f-8579-eb4ba69b1d3f
-- title:
--   Unit Vector Perp Compare: unit Vector Perp iff
-- statement:
--   The Unit Vector Perp Compare construction uses the unit Vector Perp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L84-L85

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitVectorPerpCompare
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.UnitVectorPerpCompare.unitVectorPerp_iff (D : D7) : UnitVectorOrthogonal.UnitVectorPerp D ↔ SelfDualLatticeComplements.UnitVectorPerp D := by sorry
