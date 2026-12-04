-- Prove2me | Theorems.hex_f7.hex_2c.Thm_P2M_GlobalTheory_Decompl_res__eq_one_of_chi_873125a0eff8
-- name    : P2M_GlobalTheory_Decompl_res__eq_one_of_chi_873125a0eff8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:31.904473+00:00
-- url     : https://prove2.me/theorems/f72c7ef5-c9a6-53ae-bb11-4b9a2863ee59
-- title:
--   P2 M Global Theory Decompl res  eq one of chi 873125a0eff8: P2 M Global Theory Decompl res  eq one of chi 873125a0eff8
-- statement:
--   The P2 M Global Theory Decompl res  eq one of chi 873125a0eff8 construction uses the P2 M Global Theory Decompl res  eq one of chi 873125a0eff8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicTowerFixesEpsilonRootsResGammaTrivial.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicTowerFixesEpsilonRootsResGammaTrivial.lean#L14-L23

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixesEpsilonRootsResGammaTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl

theorem P2M_GlobalTheory_Decompl_res__eq_one_of_chi_873125a0eff8 {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
    (g : ↥(GK K)) (h1 : P.χQ g = 1) : W.resΓ g = 1 := by sorry

alias «GlobalTheory».«Decompl».«resΓ_eq_one_of_chi» := P2M_GlobalTheory_Decompl_res__eq_one_of_chi_873125a0eff8
