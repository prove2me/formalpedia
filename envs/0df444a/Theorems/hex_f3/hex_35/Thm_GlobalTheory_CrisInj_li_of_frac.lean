-- Prove2me | Theorems.hex_f3.hex_35.Thm_GlobalTheory_CrisInj_li_of_frac
-- name    : GlobalTheory.CrisInj.li_of_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:34.883259+00:00
-- url     : https://prove2.me/theorems/f335dbec-58ea-5888-9ea0-bd528d36f16d
-- title:
--   Cris Inj: li of frac
-- statement:
--   The Cris Inj construction uses the li of frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodTensorMapInjective.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodTensorMapInjective.lean#L15-L36

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisInj

theorem GlobalTheory.CrisInj.li_of_frac {W O F L ι : Type*} [CommRing W] [IsDomain W] [CommRing O] [Algebra W O] [Field F] [Field L]
    [Algebra F L] (o : O →+* L) (ho : Function.Injective o) (hW : Function.Injective (algebraMap W O))
    (hfrac : ∀ y : F, ∃ w s : W, s ≠ 0 ∧ algebraMap F L y * o (algebraMap W O s) = o (algebraMap W O w))
    (v : ι → O) (hv : LinearIndependent W v) : LinearIndependent F fun i => o (v i) := by sorry
