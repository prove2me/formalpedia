-- Prove2me | Theorems.hex_ff.hex_76.Thm_GlobalTheory_ExpImage_IntCoc_logChi_mul
-- name    : GlobalTheory.ExpImage.IntCoc.logChi_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:07.314941+00:00
-- url     : https://prove2.me/theorems/ff76b6bf-9bc7-51de-a717-e10024b7618b
-- title:
--   Int Coc: log Chi mul
-- statement:
--   The Int Coc construction uses the log Chi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCocycleOfGeneratorAndFixing.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCocycleOfGeneratorAndFixing.lean#L53-L56

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOfQBMemLatStatement
import Definitions.hex_9f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAddFilClosedInDeRhamPeriodRingStatement
import Definitions.hex_25.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLatStatement
import Definitions.hex_ff.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCocycleOfGeneratorAndFixing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.IntCoc
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage Filter Topology
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable (LT : LocTheory)

theorem GlobalTheory.ExpImage.IntCoc.logChi_mul (σ τ : GQ l) : ((logChi LT (σ * τ) : ℤ_[l]) : ℚ_[l]) =
    ((logChi LT σ : ℤ_[l]) : ℚ_[l]) + ((logChi LT τ : ℤ_[l]) : ℚ_[l]) := by sorry
