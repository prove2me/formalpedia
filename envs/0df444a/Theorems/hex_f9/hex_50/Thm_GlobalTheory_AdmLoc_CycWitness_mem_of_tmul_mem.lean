-- Prove2me | Theorems.hex_f9.hex_50.Thm_GlobalTheory_AdmLoc_CycWitness_mem_of_tmul_mem
-- name    : GlobalTheory.AdmLoc.CycWitness.mem_of_tmul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:47:00.126146+00:00
-- url     : https://prove2.me/theorems/f9507655-3fec-5ad9-8a0c-e45709061b52
-- title:
--   Cyc Witness: mem of tmul mem
-- statement:
--   The Cyc Witness construction uses the mem of tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L19-L33

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
variable {G Qp LL R : Type} [Group G] [Field Qp] [Field LL] [Algebra Qp LL] [CommRing R] [Algebra Qp R]

theorem GlobalTheory.AdmLoc.CycWitness.mem_of_tmul_mem (S : Submodule Qp R) {v : LL} (hv : v ≠ 0) {r : R}
    (h : v ⊗ₜ[Qp] r ∈ LinearMap.range
      (AlgebraTensorModule.map (LinearMap.id : LL →ₗ[LL] LL) S.subtype)) : r ∈ S := by sorry
