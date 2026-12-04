-- Prove2me | Theorems.hex_fb.hex_53.Thm_PositivityTheory_RL_Fock_iota_tprod
-- name    : PositivityTheory.RL.Fock.iota_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:46:40.609154+00:00
-- url     : https://prove2.me/theorems/fb537be0-e07b-5a72-8fce-15ef1b5c5239
-- title:
--   Fock: iota tprod
-- statement:
--   The Fock construction uses the iota tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L240-L241

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}

theorem PositivityTheory.RL.Fock.iota_tprod (P : W → MvPolynomial N ℂ) : iota W N (PiTensorProduct.tprod ℂ P) = ∏ w, rename (Prod.mk w) (P w) := by sorry
