-- Prove2me | Theorems.hex_e9.hex_8f.Thm_GlobalTheory_ClassSumPrinc_classSum_princ_eq
-- name    : GlobalTheory.ClassSumPrinc.classSum_princ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:11.355923+00:00
-- url     : https://prove2.me/theorems/e98f5c72-ef26-5fda-a522-c28e05c376f5
-- title:
--   Class Sum Princ: class Sum princ eq
-- statement:
--   The Class Sum Princ construction uses the class Sum princ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumPrincipalLevelEqConstMulClassSum.lean#L72-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumPrincipalLevelEqConstMulClassSum.lean#L72-L92

import Mathlib
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalLevelLeLevelCharactersAgreeStatement
import Definitions.hex_4c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCosetRepresentativesLevelStatement
import Definitions.hex_64.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumRegroupFinerLevelCosetsStatement
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumTermsInvariantPrincipalLevelStatement
import Definitions.hex_26.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatumStatement
import Definitions.hex_9f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumPrincipalLevelEqConstMulClassSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.ClassSumPrinc

theorem GlobalTheory.ClassSumPrinc.classSum_princ_eq : ∀ (D : D7) (S T : HSp D) (B : Base S T), B.Good → S.SigOK → ∀ (ψ : Twist D Circle), ψ.Good → B.admitted ψ.Q →
    ∀ (ω : PairRep S T), B.IsWeil ψ.chi ω → ∀ (m : ℕ) (h₀ : Fin m → GA D S), IsClassSystem S ((GlobalTheory.FlatVecSum.princ B).levJ ψ) h₀ →
    ∀ (I : Type) [Fintype I] (h : I → GA D S), IsClassSystem S (B.levJ ψ) h →
    ∃ κ : ℂ, ∀ F ∈ B.formsC ψ, (GlobalTheory.FlatVecSum.princ B).classSum ω ψ h₀ F = κ • B.classSum ω ψ h F := by sorry
