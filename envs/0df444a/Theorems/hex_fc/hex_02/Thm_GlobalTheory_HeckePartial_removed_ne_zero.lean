-- Prove2me | Theorems.hex_fc.hex_02.Thm_GlobalTheory_HeckePartial_removed_ne_zero
-- name    : GlobalTheory.HeckePartial.removed_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:23.837562+00:00
-- url     : https://prove2.me/theorems/fc0263e4-d086-5929-8360-87d148975c19
-- title:
--   Hecke Partial: removed ne zero
-- statement:
--   The Hecke Partial construction uses the removed ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L40-L42

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar)
open GlobalTheory.LFun GlobalTheory.HeckeOne
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
open GlobalTheory GlobalTheory.HeckePartial
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HeckePartial.removed_ne_zero (T : Finset (HeightOneSpectrum (𝓞 K))) {χ : HChar K} (hu : χ.IsUnitary) {s : ℂ}
    (hs : 0 < s.re) : removed T χ s ≠ 0 := by sorry
