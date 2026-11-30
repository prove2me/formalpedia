-- Prove2me | Theorems.hex_e8.hex_8a.Thm_ColomboGeneralK2_Odd_betaColumns_pairIntegrable
-- name    : ColomboGeneralK2.Odd.betaColumns_pairIntegrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:45.862559+00:00
-- url     : https://prove2.me/theorems/e88a458a-e128-5bab-99fd-87a5d8947b4b
-- title:
--   Odd: beta Columns pair Integrable
-- statement:
--   The paired truncated-power columns satisfy the entrywise integrability
--   hypothesis used by the arbitrary-size de Bruijn theorem.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaIntegral.lean#L59-L64
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaIntegral.lean#L59-L64

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.betaColumns_pairIntegrable {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    PairIntegrable volume (betaColumns r x) := by sorry
