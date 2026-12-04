-- Prove2me | Theorems.hex_e9.hex_80.Thm_GlobalTheory_AdmLoc_CycWitness_fixed_iff
-- name    : GlobalTheory.AdmLoc.CycWitness.fixed_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:47:53.000408+00:00
-- url     : https://prove2.me/theorems/e980de28-8a55-5eec-a5a2-903d1bd214ee
-- title:
--   Cyc Witness: fixed iff
-- statement:
--   The Cyc Witness construction uses the fixed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L40-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L40-L81

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.AdmLoc.CycWitness.fixed_iff (act : G → R →ₗ[Qp] R) (hmul : ∀ g x y, act g (x * y) = act g x * act g y)
    (hinv : ∀ b, (∀ g, act g b = b) → ∃ q : Qp, algebraMap Qp R q = b) {u : R} (hu : IsUnit u)
    (c : G → Qp) (hc : ∀ g, c g • act g u = u) (θ : G →* LLˣ)
    (hθ : ∀ g, (θ g : LL) = algebraMap Qp LL (c g)) (x : LL ⊗[Qp] R) :
    (∀ g, AlgebraTensorModule.map (charRep θ g) (act g) x = x) ↔
      x ∈ Submodule.span LL {(1 : LL) ⊗ₜ[Qp] u} := by sorry
