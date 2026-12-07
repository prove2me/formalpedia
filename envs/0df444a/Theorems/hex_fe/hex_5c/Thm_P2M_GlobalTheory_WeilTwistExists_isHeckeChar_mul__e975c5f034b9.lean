-- Prove2me | Theorems.hex_fe.hex_5c.Thm_P2M_GlobalTheory_WeilTwistExists_isHeckeChar_mul__e975c5f034b9
-- name    : P2M_GlobalTheory_WeilTwistExists_isHeckeChar_mul__e975c5f034b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:58.331286+00:00
-- url     : https://prove2.me/theorems/fe5cfaa0-2ffd-5a86-8639-e4a91bc48084
-- title:
--   P2 M Global Theory Weil Twist Exists is Hecke Char mul  e975c5f034b9: P2 M Global Theory Weil Twist Exists is Hecke Char mul  e975c5f034b9
-- statement:
--   The P2 M Global Theory Weil Twist Exists is Hecke Char mul  e975c5f034b9 construction uses the P2 M Global Theory Weil Twist Exists is Hecke Char mul  e975c5f034b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeilRepGoodTwist.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeilRepGoodTwist.lean#L26-L28

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepGoodTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilTwistExists
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_WeilTwistExists_isHeckeChar_mul__e975c5f034b9 {χ χ' : (AE D)ˣ →* Circle} (h : IsHeckeChar D χ) (h' : IsHeckeChar D χ') :
    IsHeckeChar D (χ * χ') := by sorry

alias «GlobalTheory».«WeilTwistExists».«isHeckeChar_mul'» := P2M_GlobalTheory_WeilTwistExists_isHeckeChar_mul__e975c5f034b9
