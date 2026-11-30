-- Prove2me | Theorems.hex_f4.hex_e7.Thm_GlobalTheory_CompanionTheory_KerFc_unitaryUnit_inv_val
-- name    : GlobalTheory.CompanionTheory.KerFc.unitaryUnit_inv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:06.953147+00:00
-- url     : https://prove2.me/theorems/f4e7e991-b05b-5f33-88dc-f09bc3fc715e
-- title:
--   Ker Fc: unitary Unit inv val
-- statement:
--   The Ker Fc construction uses the unitary Unit inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L22-L23

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_cc.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.unitaryUnit_inv_val {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) :
    ((unitaryUnit k)⁻¹ : G n).val = (k⁻¹).1 := by sorry
