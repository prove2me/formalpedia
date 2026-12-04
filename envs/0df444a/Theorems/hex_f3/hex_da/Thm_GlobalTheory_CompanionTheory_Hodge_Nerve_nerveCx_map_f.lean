-- Prove2me | Theorems.hex_f3.hex_da.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_nerveCx_map_f
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_map_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:13.541904+00:00
-- url     : https://prove2.me/theorems/f3da373f-2eb2-5b0e-aefe-946dbdfb0581
-- title:
--   Nerve: nerve Cx map f
-- statement:
--   The Nerve construction uses the nerve Cx map f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L97-L98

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

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_map_f {G G' : C ⥤ ModuleCat.{0} R} (φ : G ⟶ G') (n : ℕ) (f : NC G n) (c : Fin (n + 1) ⥤ C) :
    (show NC G' n from ((nerveCx.map φ).f n).hom f) c = (φ.app _).hom (f c) := by sorry
