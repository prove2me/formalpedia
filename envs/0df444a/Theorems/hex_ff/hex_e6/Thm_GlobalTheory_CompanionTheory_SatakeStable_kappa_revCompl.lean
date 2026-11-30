-- Prove2me | Theorems.hex_ff.hex_e6.Thm_GlobalTheory_CompanionTheory_SatakeStable_kappa_revCompl
-- name    : GlobalTheory.CompanionTheory.SatakeStable.kappa_revCompl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:52:01.406584+00:00
-- url     : https://prove2.me/theorems/ffe6c278-6a69-5070-90f7-3a92de8949fd
-- title:
--   Satake Stable: kappa rev Compl
-- statement:
--   The Satake Stable construction uses the kappa rev Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L135-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L135-L141

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable

theorem GlobalTheory.CompanionTheory.SatakeStable.kappa_revCompl (S : Finset (Fin n)) : kappa F (revCompl S) = kappa F S := by sorry
