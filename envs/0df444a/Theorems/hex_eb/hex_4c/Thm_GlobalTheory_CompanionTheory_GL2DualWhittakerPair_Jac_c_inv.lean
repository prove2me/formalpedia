-- Prove2me | Theorems.hex_eb.hex_4c.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_c_inv
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.c_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:07.415866+00:00
-- url     : https://prove2.me/theorems/eb4c273a-318f-58c6-9aef-7bcdae5d3162
-- title:
--   Jac: c inv
-- statement:
--   The Jac construction uses the c inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L39-L43

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.c_inv : (dg2 (-1) (-1) : GL (Fin 2) F)⁻¹ = dg2 (-1) (-1) := by sorry
