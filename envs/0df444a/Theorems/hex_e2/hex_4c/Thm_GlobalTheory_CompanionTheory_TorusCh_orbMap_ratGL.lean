-- Prove2me | Theorems.hex_e2.hex_4c.Thm_GlobalTheory_CompanionTheory_TorusCh_orbMap_ratGL
-- name    : GlobalTheory.CompanionTheory.TorusCh.orbMap_ratGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:16.919519+00:00
-- url     : https://prove2.me/theorems/e24cea94-cb4c-5f36-8a9c-7b9a0c997ccb
-- title:
--   Torus Ch: orb Map rat GL
-- statement:
--   The Torus Ch construction uses the orb Map rat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralizerCompactReduction.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralizerCompactReduction.lean#L41-L44

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_ad.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.TorusCh.orbMap_ratGL (d r : GL (Fin n) E) :
    orbMap d (ratGL E n r) = ratGL E n (r * d * (thetaE E n r)⁻¹) := by sorry
