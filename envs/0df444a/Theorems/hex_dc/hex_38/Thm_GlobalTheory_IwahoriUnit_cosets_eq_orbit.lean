-- Prove2me | Theorems.hex_dc.hex_38.Thm_GlobalTheory_IwahoriUnit_cosets_eq_orbit
-- name    : GlobalTheory.IwahoriUnit.cosets_eq_orbit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:01:06.086086+00:00
-- url     : https://prove2.me/theorems/dc38ebc2-5b9d-57c8-a531-1ede3e2e9689
-- title:
--   Iwahori Unit: cosets eq orbit
-- statement:
--   The Iwahori Unit construction uses the cosets eq orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTracePowRestrictNeZero.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTracePowRestrictNeZero.lean#L19-L28

import Mathlib
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTracePowRestrictNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.GLDoubling
open GlobalTheory GlobalTheory.IwahoriUnit
variable {G : Type} [Group G]

theorem GlobalTheory.IwahoriUnit.cosets_eq_orbit (I : Subgroup G) (x : G) : cosets I x = MulAction.orbit I (x : G ⧸ I) := by sorry
