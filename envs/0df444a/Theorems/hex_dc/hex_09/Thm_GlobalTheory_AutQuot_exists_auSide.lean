-- Prove2me | Theorems.hex_dc.hex_09.Thm_GlobalTheory_AutQuot_exists_auSide
-- name    : GlobalTheory.AutQuot.exists_auSide
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:15:31.381644+00:00
-- url     : https://prove2.me/theorems/dc09a5b8-bd86-5e79-a93b-216444be5fa2
-- title:
--   Aut Quot: exists au Side
-- statement:
--   The Aut Quot construction uses the exists au Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAutomorphicSideEmptyLocal.lean#L212-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAutomorphicSideEmptyLocal.lean#L212-L228

import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_63.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClassStatement
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SatakeParametersInertPlaceIndependentOfModelStatement
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_b3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightContragredientExistsUniqueStatement
import Definitions.hex_93.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordinateModelOfAlgWeightStatement
import Definitions.hex_3b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicRepCmQuotientModelStatement
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIsoStatement
import Definitions.hex_51.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentConjSplitPlaceStatement
import Definitions.hex_04.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalReciprocityUnramifiedSphericalStatement
import Definitions.hex_fb.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SphericalVectorFixedLocalStatement
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocal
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutQuot
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
set_option maxHeartbeats 1000000

theorem GlobalTheory.AutQuot.exists_auSide (hE : IsEmpty D.nd.Loc) :
    ∃ (C : NBC D.naut) (A : AUSide (setBC D C)), AUTrue hL (setBC D C) T A := by sorry
