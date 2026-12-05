-- Prove2me | Theorems.hex_f3.hex_bc.Thm_GlobalTheory_T_glIntegral_inv_mul_of_lattice_map_eq
-- name    : GlobalTheory.T.glIntegral_inv_mul_of_lattice_map_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:31:22.945634+00:00
-- url     : https://prove2.me/theorems/f3bc2365-b8d9-5208-b3db-2a0683086602
-- title:
--   T: gl Integral inv mul of lattice map eq
-- statement:
--   The T construction uses the gl Integral inv mul of lattice map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEqStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEqStatement.lean#L5-L6

import Mathlib
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glIntegral_inv_mul_of_lattice_map_eq : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (r : ℕ) (h h' : GL (Fin r) K), (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) = (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) → GlobalTheory.SplitHecke.GInt O (h⁻¹ * h') := by sorry
