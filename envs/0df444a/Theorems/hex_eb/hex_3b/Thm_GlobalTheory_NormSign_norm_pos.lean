-- Prove2me | Theorems.hex_eb.hex_3b.Thm_GlobalTheory_NormSign_norm_pos
-- name    : GlobalTheory.NormSign.norm_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:47.782449+00:00
-- url     : https://prove2.me/theorems/eb3bd185-c608-5692-bf57-4abb1892dc65
-- title:
--   Norm Sign: norm pos
-- statement:
--   The Norm Sign construction uses the norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L305-L309

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.norm_pos : ∀ (D : D7) (t : 𝓞 D.host.E) (B : Ideal (𝓞 D.host.E)), t ≠ 0 → D.host.conj (t : D.host.E) = t →
    Ideal.span {t} = B * (D.host.conj • B) → 0 < (∏ τ, embT D τ (t : D.host.E)).re := by sorry
