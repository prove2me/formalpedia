-- Prove2me | Theorems.hex_e6.hex_df.Thm_GlobalTheory_CompanionTheory_LinRedFactor_unitary_mul_star
-- name    : GlobalTheory.CompanionTheory.LinRedFactor.unitary_mul_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:43.377908+00:00
-- url     : https://prove2.me/theorems/e6dfdbf9-c16d-4947-8ff6-664199eb99eb
-- title:
--   Lin Red Factor: unitary mul star
-- statement:
--   The Lin Red Factor construction uses the unitary mul star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L26-L28

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LinRedFactor.unitary_mul_star {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U * Uᴴ = 1 := by sorry
