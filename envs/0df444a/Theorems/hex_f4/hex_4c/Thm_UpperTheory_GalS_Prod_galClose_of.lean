-- Prove2me | Theorems.hex_f4.hex_4c.Thm_UpperTheory_GalS_Prod_galClose_of
-- name    : UpperTheory.GalS.Prod.galClose_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:53:14.431618+00:00
-- url     : https://prove2.me/theorems/f44c0b0b-2af2-5357-a1f2-bbecff1483f1
-- title:
--   Prod: gal Close of
-- statement:
--   The Prod construction uses the gal Close of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/InducesOfIsInduced.lean#L145-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/InducesOfIsInduced.lean#L145-L158

import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOfSamePlace
import Definitions.hex_bf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfHyp
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystalline
import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_UnrRecOfHasSat
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_2a.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InducesOfIsInduced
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Prod
open GlobalTheory GlobalTheory.GalFirstClause Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.GalOfCusp GlobalTheory.HeckeGal

theorem UpperTheory.GalS.Prod.galClose_of (hPr : GlobalTheory.NRows.Hypotheses₂) (hC : CarU) (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D) :
    AutomorphicGaloisAdmissible D.nd D.naut := by sorry
