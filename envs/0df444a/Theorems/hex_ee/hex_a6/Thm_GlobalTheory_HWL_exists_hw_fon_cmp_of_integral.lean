-- Prove2me | Theorems.hex_ee.hex_a6.Thm_GlobalTheory_HWL_exists_hw_fon_cmp_of_integral
-- name    : GlobalTheory.HWL.exists_hw_fon_cmp_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:36.446483+00:00
-- url     : https://prove2.me/theorems/eea64e18-f056-5a24-aafe-5b84984826c3
-- title:
--   HWL: exists hw fon cmp of integral
-- statement:
--   The HWL construction uses the exists hw fon cmp of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachFunctorComparisonOfBhattScholze.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachFunctorComparisonOfBhattScholze.lean#L12-L16

import Mathlib
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeCoefficientsOfPadicIntLatticesStatement
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachFunctorComparisonOfBhattScholze
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.HWL

theorem GlobalTheory.HWL.exists_hw_fon_cmp_of_integral : GlobalTheory.Published.BhattScholzeIntegral →
    ∀ D : D7, ∃ (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Nonempty (CmpOf D.loc D.locA HW F) := by sorry
