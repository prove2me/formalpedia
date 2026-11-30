-- Prove2me | Theorems.hex_ed.hex_04.Thm_GlobalTheory_CompanionTheory_CTFin_ProdTrick_exists_finset_separating
-- name    : GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finset_separating
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:36:55.213156+00:00
-- url     : https://prove2.me/theorems/ed04233c-f01e-5502-a7cf-618c2356545a
-- title:
--   Prod Trick: exists finset separating
-- statement:
--   The Prod Trick construction uses the exists finset separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparatelyFiniteDimFunctionsFinite.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparatelyFiniteDimFunctionsFinite.lean#L9-L11

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_4a.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFinsetSeparating
import Definitions.hex_34.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparatelyFiniteDimFunctionsFinite
import Theorems.hex_e9.hex_5f.Thm_UpperTheory_Reformulated_B_Qp2_exists_finset_separating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.ProdTrick

theorem GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finset_separating {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ T : Finset X, ∀ v ∈ V, (∀ x ∈ T, v x = 0) → v = 0 := by sorry
