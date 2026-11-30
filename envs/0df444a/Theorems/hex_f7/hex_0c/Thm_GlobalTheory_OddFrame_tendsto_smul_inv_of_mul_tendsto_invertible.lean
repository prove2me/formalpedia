-- Prove2me | Theorems.hex_f7.hex_0c.Thm_GlobalTheory_OddFrame_tendsto_smul_inv_of_mul_tendsto_invertible
-- name    : GlobalTheory.OddFrame.tendsto_smul_inv_of_mul_tendsto_invertible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:58:08.221248+00:00
-- url     : https://prove2.me/theorems/f70ce6ce-6d8a-46cb-81b5-c13c8dde980e
-- title:
--   Odd Frame: tendsto smul inv of mul tendsto invertible
-- statement:
--   The Odd Frame construction uses the tendsto smul inv of mul tendsto invertible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSmulInvOfMulTendstoInvertibleMatrix.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSmulInvOfMulTendstoInvertibleMatrix.lean#L9-L34

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_8d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.tendsto_smul_inv_of_mul_tendsto_invertible (r : ℕ) (A U : ℍ → Matrix (Fin r) (Fin r) ℂ)
    (L : Matrix (Fin r) (Fin r) ℂ) (d : ℍ → ℂ) (hL : L.det ≠ 0)
    (hAU : Tendsto (fun τ => A τ * U τ) atImInfty (𝓝 L))
    (hdU : Tendsto (fun τ => d τ • U τ) atImInfty (𝓝 0)) :
    Tendsto (fun τ => d τ • (A τ)⁻¹) atImInfty (𝓝 0) := by sorry
