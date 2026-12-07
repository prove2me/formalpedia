-- Prove2me | Theorems.hex_de.hex_6f.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_mem_integralGL
-- name    : GlobalTheory.CompanionTheory.LFUDom.antiTrGL_mem_integralGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:56.747587+00:00
-- url     : https://prove2.me/theorems/de6f57bf-13f6-53e4-86bb-d56eb2a3c9ff
-- title:
--   LFUDom: anti Tr GL mem integral GL
-- statement:
--   The LFUDom construction uses the anti Tr GL mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L59-L64

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.antiTrGL_mem_integralGL {x : GL (Fin 2) F} (hx : x ∈ integralGL F 2) :
    antiTrGL x ∈ integralGL F 2 := by sorry
