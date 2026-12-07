-- Prove2me | Theorems.hex_df.hex_84.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_scalar_diagonal_one_one
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.scalar_diagonal_one_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:18.45148+00:00
-- url     : https://prove2.me/theorems/df84d192-b541-5540-9abf-580c610ce954
-- title:
--   Rankin Torus Vanishing: scalar diagonal one one
-- statement:
--   The Rankin Torus Vanishing construction uses the scalar diagonal one one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L30-L33

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.scalar_diagonal_one_one : (dg2 1 1 : GL (Fin 2) R) = 1 := by sorry
