-- Prove2me | Theorems.hex_e1.hex_8e.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_quot
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:47.033328+00:00
-- url     : https://prove2.me/theorems/e18e14c7-43b8-5e73-b341-69591aea34d1
-- title:
--   Drho: has FDeriv At quot
-- statement:
--   The Drho construction uses the has FDeriv At quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L61-L70

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho

theorem GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_quot {f g : M22 → ℂ} {f' g' : M22 →L[ℝ] ℂ} {h : M22}
    (hf : HasFDerivAt f f' h) (hg : HasFDerivAt g g' h) (h0 : g h ≠ 0) :
    HasFDerivAt (fun x => f x / g x) ((g h)⁻¹ • f' + (f h * (-(g h ^ 2)⁻¹)) • g') h := by sorry
