-- Prove2me | Theorems.hex_fd.hex_b6.Thm_GlobalTheory_RecT_cuspReadT_of_cuspRead
-- name    : GlobalTheory.RecT.cuspReadT_of_cuspRead
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:51.113321+00:00
-- url     : https://prove2.me/theorems/fdb6b02c-3c5f-5cec-88c8-699ba415fc79
-- title:
--   Rec T: cusp Read T of cusp Read
-- statement:
--   The Rec T construction uses the cusp Read T of cusp Read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspReadTOfCuspRead.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspReadTOfCuspRead.lean#L116-L118

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_ea.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Nontrivial
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglands
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RecT
open GlobalTheory.RowTie
variable {rc : RecFam} {D : D7} {T : WDTie D.nd D.naut}
open Formalism.MainNotions Formalism.MainNotions.N ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC

theorem GlobalTheory.RecT.cuspReadT_of_cuspRead {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    {rc : RecMap A} (h : CuspRead rc) : CuspReadT rc := by sorry
