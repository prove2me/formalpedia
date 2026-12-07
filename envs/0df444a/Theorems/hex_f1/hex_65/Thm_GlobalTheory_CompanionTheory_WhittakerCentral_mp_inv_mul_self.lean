-- Prove2me | Theorems.hex_f1.hex_65.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_mp_inv_mul_self
-- name    : GlobalTheory.CompanionTheory.WhittakerCentral.mp_inv_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:58.534671+00:00
-- url     : https://prove2.me/theorems/f165de46-da5a-5b9b-91cf-f292dfe0a341
-- title:
--   Whittaker Central: mp inv mul self
-- statement:
--   The Whittaker Central construction uses the mp inv mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCentralCharacter.lean#L28-L29

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerCentral
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerCentral.mp_inv_mul_self (a : Fˣ) (s : ℂ) : mp a⁻¹ s * mp a s = 1 := by sorry
