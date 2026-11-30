-- Prove2me | Theorems.hex_ef.hex_36.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OpenSmooth_isOpen_rightPeriods
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OpenSmooth.isOpen_rightPeriods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:02:19.095712+00:00
-- url     : https://prove2.me/theorems/ef364c9a-7652-4f69-b0b4-d7ce909a2233
-- title:
--   Open Smooth: is Open right Periods
-- statement:
--   The Open Smooth construction uses the is Open right Periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenRightInvarianceOrbitCoefficient.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenRightInvarianceOrbitCoefficient.lean#L12-L28

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_3b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbedding
import Definitions.hex_77.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceOrbitCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OpenSmooth

theorem GlobalTheory.CompanionTheory.BZPhiPG.OpenSmooth.isOpen_rightPeriods {G Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (F : G → Z)
    (N : Set G) (hN : N ∈ nhds (1 : G)) (h : ∀ g ∈ N, ∀ m, F (m * g) = F m) :
    IsOpen {g : G | ∀ m, F (m * g) = F m} := by sorry
