-- Prove2me | Theorems.hex_f0.hex_c3.Thm_GlobalTheory_T_breuilKisin_partC_of_partA_partB_finite_level
-- name    : GlobalTheory.T.breuilKisin_partC_of_partA_partB_finite_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:39.57213+00:00
-- url     : https://prove2.me/theorems/f0c308b1-5264-57e0-8790-d7110916baf5
-- title:
--   T: breuil Kisin part C of part A part B finite level
-- statement:
--   The T construction uses the breuil Kisin part C of part A part B finite level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPartCOfPartAPartBFiniteLevelStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinPartCOfPartAPartBFiniteLevelStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPartCOfPartAPartBFiniteLevel
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_61.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPartCOfPartAPartBFiniteLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.breuilKisin_partC_of_partA_partB_finite_level : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ K : FinExt l, bkACore (P.PD K) → bkBCore (P.PD K) → Formalism.MainNotions.LocalSituation.bkC (P.PD K) := by sorry
