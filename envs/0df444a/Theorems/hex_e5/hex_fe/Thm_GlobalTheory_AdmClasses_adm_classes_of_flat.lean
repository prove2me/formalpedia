-- Prove2me | Theorems.hex_e5.hex_fe.Thm_GlobalTheory_AdmClasses_adm_classes_of_flat
-- name    : GlobalTheory.AdmClasses.adm_classes_of_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:36.127789+00:00
-- url     : https://prove2.me/theorems/e5fef0f1-4e2a-55a6-b2bf-bf3b52827a34
-- title:
--   Adm Classes: adm classes of flat
-- statement:
--   The Adm Classes construction uses the adm classes of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L338-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L338-L358

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem GlobalTheory.AdmClasses.adm_classes_of_flat {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P) (hC : S.Closed) (hA : S.StdAdm)
    {M : Type} [AddCommGroup M] [Module S.O M] [Module.Flat S.O M] (W : Representation S.O S.G M)
    (hW : S.CoefAdm W) : S.Lem0 W := by sorry
