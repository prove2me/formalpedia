-- Prove2me | Theorems.hex_ea.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_finrank_twMod
-- name    : GlobalTheory.CompanionTheory.Ar.TwModule.finrank_twMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:22.592423+00:00
-- url     : https://prove2.me/theorems/ea70719c-7a01-4bf5-b471-8ce9e098b614
-- title:
--   Tw Module: finrank tw Mod
-- statement:
--   The Tw Module construction uses the finrank tw Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L70-L71

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]

theorem GlobalTheory.CompanionTheory.Ar.TwModule.finrank_twMod : Module.finrank O (TwMod s L) = Module.finrank O L := by sorry
