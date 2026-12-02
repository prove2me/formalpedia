-- Prove2me | Theorems.hex_fd.hex_9d.Thm_GlobalTheory_CompanionTheory_RootPowLC_isUnit_appTop_of_mem
-- name    : GlobalTheory.CompanionTheory.RootPowLC.isUnit_appTop_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:20.741802+00:00
-- url     : https://prove2.me/theorems/fd9d7942-d53a-50dd-be2c-81adca5e4b6e
-- title:
--   Root Pow LC: is Unit app Top of mem
-- statement:
--   The Root Pow LC construction uses the is Unit app Top of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBasicOpenOfIsUnitSub.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBasicOpenOfIsUnitSub.lean#L38-L45

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6c.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBasicOpenOfIsUnitSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootPowLC

theorem GlobalTheory.CompanionTheory.RootPowLC.isUnit_appTop_of_mem {V U : Scheme.{0}} (g : V ⟶ U) (x : Γ(U, ⊤))
    (h : ∀ v : V, g v ∈ U.basicOpen x) : IsUnit (g.appTop.hom x) := by sorry
