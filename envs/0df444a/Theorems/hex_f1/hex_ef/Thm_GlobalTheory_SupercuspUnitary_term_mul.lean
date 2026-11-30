-- Prove2me | Theorems.hex_f1.hex_ef.Thm_GlobalTheory_SupercuspUnitary_term_mul
-- name    : GlobalTheory.SupercuspUnitary.term_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:34:39.777467+00:00
-- url     : https://prove2.me/theorems/f1ef4b02-429b-5c43-bb50-5bc4088acf75
-- title:
--   Supercusp Unitary: term mul
-- statement:
--   The Supercusp Unitary construction uses the term mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitarizableComplexRepOfSupercuspidalUnitaryCentralCharacter.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitarizableComplexRepOfSupercuspidalUnitaryCentralCharacter.lean#L33-L39

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_92.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarizableComplexRepOfSupercuspidalUnitaryCentralCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.SupercuspUnitary
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SupercuspUnitary.term_mul {ρ : Representation ℂ G V} {l : Module.Dual ℂ V} (v w : V) (g : G) {h : G}
    (hh : h ∈ scal ρ l) : term ρ l v w (g * h) = term ρ l v w g := by sorry
