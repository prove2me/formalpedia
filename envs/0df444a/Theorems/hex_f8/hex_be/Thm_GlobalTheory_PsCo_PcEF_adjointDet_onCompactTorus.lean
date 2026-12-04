-- Prove2me | Theorems.hex_f8.hex_be.Thm_GlobalTheory_PsCo_PcEF_adjointDet_onCompactTorus
-- name    : GlobalTheory.PsCo.PcEF.adjointDet_onCompactTorus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:29:17.773376+00:00
-- url     : https://prove2.me/theorems/f8bef2da-8986-54c5-8cc2-fd903972fbd3
-- title:
--   Pc EF: adjoint Det on Compact Torus
-- statement:
--   The Pc EF construction uses the adjoint Det on Compact Torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L59-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L59-L86

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory.PsCo.PcEF
open PhysicalTorus

theorem GlobalTheory.PsCo.PcEF.adjointDet_onCompactTorus : PhysTor := by sorry
