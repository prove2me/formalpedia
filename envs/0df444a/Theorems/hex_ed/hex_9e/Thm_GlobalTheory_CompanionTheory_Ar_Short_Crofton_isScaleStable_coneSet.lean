-- Prove2me | Theorems.hex_ed.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_isScaleStable_coneSet
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.isScaleStable_coneSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:04.712144+00:00
-- url     : https://prove2.me/theorems/ed9e0ef7-39bb-5bca-a71c-8205431ecb52
-- title:
--   Crofton: is Scale Stable cone Set
-- statement:
--   The Crofton construction uses the is Scale Stable cone Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L36-L40

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.isScaleStable_coneSet {n : ℕ} (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)}
    (hJ : IsProjPrime J) : IsScaleStable (coneSet h J) := by sorry
