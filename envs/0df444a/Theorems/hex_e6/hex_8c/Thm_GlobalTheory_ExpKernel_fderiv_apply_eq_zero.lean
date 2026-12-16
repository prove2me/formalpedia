-- Prove2me | Theorems.hex_e6.hex_8c.Thm_GlobalTheory_ExpKernel_fderiv_apply_eq_zero
-- name    : GlobalTheory.ExpKernel.fderiv_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:03.99695+00:00
-- url     : https://prove2.me/theorems/e68cb2b0-18df-559c-b334-c3b17fb94730
-- title:
--   Exp Kernel: fderiv apply eq zero
-- statement:
--   The Exp Kernel construction uses the fderiv apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFibreExponentialKernelFullLattice.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFibreExponentialKernelFullLattice.lean#L16-L27

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_ca.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismDescendsToAlgebraic
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_5f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreExponentialKernelFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.ExpKernel

theorem GlobalTheory.ExpKernel.fderiv_apply_eq_zero {g : ℕ} (h : (Fin g → ℂ) → ℂ) (w : Fin g → ℂ) (hc : ∀ t : ℂ, h (t • w) = h 0) :
    fderiv ℂ h 0 w = 0 := by sorry
