-- Prove2me | Theorems.hex_eb.hex_53.Thm_GlobalTheory_free_of_X_regular_quotient_torsionFree_scalarTower
-- name    : GlobalTheory.free_of_X_regular_quotient_torsionFree_scalarTower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:04.314811+00:00
-- url     : https://prove2.me/theorems/eb532938-972f-43f4-8c49-e49530b3a260
-- title:
--   Global Theory: free of X regular quotient torsion Free scalar Tower
-- statement:
--   The Global Theory construction uses the free of X regular quotient torsion Free scalar Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FreeOfXRegularQuotientTorsionFreeScalarTower.lean#L7-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FreeOfXRegularQuotientTorsionFreeScalarTower.lean#L7-L133

import Mathlib
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PowerSeries

theorem GlobalTheory.free_of_X_regular_quotient_torsionFree_scalarTower (O M : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module (PowerSeries O) M]
    [Module.Finite (PowerSeries O) M] [Module O M] [IsScalarTower O (PowerSeries O) M]
    (hX : ∀ x : M, (PowerSeries.X : PowerSeries O) • x = 0 → x = 0)
    (hT : ∀ (c : O) (x : M), c ≠ 0 →
      (∃ y : M, (PowerSeries.C c : PowerSeries O) • x = (PowerSeries.X : PowerSeries O) • y) →
      ∃ y : M, x = (PowerSeries.X : PowerSeries O) • y) :
    Module.Free (PowerSeries O) M := by sorry
