-- Prove2me | Theorems.hex_ec.hex_ba.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTrGL_rowRep
-- name    : GlobalTheory.CompanionTheory.LFUDom.antiTrGL_rowRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:57.84523+00:00
-- url     : https://prove2.me/theorems/ecba2923-1ff6-5e57-b183-c1d3d9b67938
-- title:
--   LFUDom: anti Tr GL row Rep
-- statement:
--   The LFUDom construction uses the anti Tr GL row Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMatrixRowRepExists.lean#L66-L75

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

theorem GlobalTheory.CompanionTheory.LFUDom.antiTrGL_rowRep (l : Fin 2 → ℕ) (c : NormalData F l) :
    antiTrGL (rowRep (l 1) (l 0) (c ⟨(0, 1), by decide⟩)) = normalGL F l c := by sorry
