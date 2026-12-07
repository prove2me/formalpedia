-- Prove2me | Theorems.hex_e0.hex_12.Thm_GlobalTheory_CompanionTheory_RSUnram_mp_eq
-- name    : GlobalTheory.CompanionTheory.RSUnram.mp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:57.841204+00:00
-- url     : https://prove2.me/theorems/e0128715-cb43-5368-9344-4325f3dbe95a
-- title:
--   RSUnram: mp eq
-- statement:
--   The RSUnram construction uses the mp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L282-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergLocalFactor.lean#L282-L292

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedCharacterEquivariance
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnram
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RSUnram.mp_eq (a : Fˣ) {n : ℕ} (h : ord (a : F) = n) (u : ℂ) :
    Ad3.mp a u = ((residueCard F : ℂ) ^ (-u)) ^ n := by sorry
