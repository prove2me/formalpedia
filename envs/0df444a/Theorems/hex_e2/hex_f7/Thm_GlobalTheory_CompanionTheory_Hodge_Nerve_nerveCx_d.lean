-- Prove2me | Theorems.hex_e2.hex_f7.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_nerveCx_d
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:55:47.112831+00:00
-- url     : https://prove2.me/theorems/e2f7ff88-c015-5167-91b2-6834eb3499f1
-- title:
--   Nerve: nerve Cx d
-- statement:
--   The Nerve construction uses the nerve Cx d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L83-L95

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_d (G : C ⥤ ModuleCat.{0} R) (n : ℕ) :
    (nerveCx.obj G).d n (n + 1) = ModuleCat.ofHom (dNC G n) := by sorry
