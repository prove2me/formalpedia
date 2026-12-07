-- Prove2me | Theorems.hex_f4.hex_4a.Thm_GlobalTheory_CompanionTheory_WhittakerPsi_det_left_unipotent_mul
-- name    : GlobalTheory.CompanionTheory.WhittakerPsi.det_left_unipotent_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:23.634844+00:00
-- url     : https://prove2.me/theorems/f44a13b7-5b9e-54b0-8131-496d1e15b946
-- title:
--   Whittaker Psi: det left unipotent mul
-- statement:
--   The Whittaker Psi construction uses the det left unipotent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerAdditiveCharacterEquivariance.lean#L15-L21

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerPsi.det_left_unipotent_mul (x : F) (g : GL (Fin 2) F) :
    GeneralLinearGroup.det (uni2 x * g) = GeneralLinearGroup.det g := by sorry
