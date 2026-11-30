-- Prove2me | Theorems.hex_f3.hex_9a.Thm_GlobalTheory_CompanionTheory_UnramDual_res_indep
-- name    : GlobalTheory.CompanionTheory.UnramDual.res_indep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:03.203223+00:00
-- url     : https://prove2.me/theorems/f39a1158-5f3d-4aa4-9b5c-508bec0ce3c9
-- title:
--   Unram Dual: res indep
-- statement:
--   The Unram Dual construction uses the res indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L12-L34

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
variable {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.UnramDual.res_indep (e : ι → A ≃+* A) (hd : ∀ i j, i ≠ j → ∃ x, IsUnit (e i x - e j x))
    (c : ι → ResidueField A)
    (hc : ∀ x : A, ∑ i, c i * residue A (e i x) = 0) : c = 0 := by sorry
