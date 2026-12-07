-- Prove2me | Theorems.hex_f2.hex_4a.Thm_GlobalTheory_CompanionTheory_LFTor_rpow_torus
-- name    : GlobalTheory.CompanionTheory.LFTor.rpow_torus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:14.598532+00:00
-- url     : https://prove2.me/theorems/f24a6671-38b1-51a3-b7d0-ebbbf22c1758
-- title:
--   LFTor: rpow torus
-- statement:
--   The LFTor construction uses the rpow torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusReduction.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalTorusReduction.lean#L24-L32

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction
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
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTor
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFTor.rpow_torus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (1 / 2 : ℝ) * (a ^ (1 / 4 : ℝ) * b ^ (-(1 / 2) : ℝ)) = a ^ (3 / 4 : ℝ) := by sorry
