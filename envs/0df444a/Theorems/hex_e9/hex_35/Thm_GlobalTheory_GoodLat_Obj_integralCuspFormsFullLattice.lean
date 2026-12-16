-- Prove2me | Theorems.hex_e9.hex_35.Thm_GlobalTheory_GoodLat_Obj_integralCuspFormsFullLattice
-- name    : GlobalTheory.GoodLat.Obj.integralCuspFormsFullLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:56:57.787314+00:00
-- url     : https://prove2.me/theorems/e935e806-02eb-57d1-98e8-c0872578a61c
-- title:
--   Obj: integral Cusp Forms Full Lattice
-- statement:
--   The Obj construction uses the integral Cusp Forms Full Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCuspFormsFullLattice.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCuspFormsFullLattice.lean#L22-L26

import Mathlib
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfPow
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Obj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT

theorem GlobalTheory.GoodLat.Obj.integralCuspFormsFullLattice : GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice.IntegralCuspFormsFullLattice := by sorry
