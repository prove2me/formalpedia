-- Prove2me | Theorems.hex_ea.hex_65.Thm_GlobalTheory_TwistDetStabAll_finPart_off_mem
-- name    : GlobalTheory.TwistDetStabAll.finPart_off_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:23.39178+00:00
-- url     : https://prove2.me/theorems/ea65713f-ceb5-5e72-88d2-9085fc32e21f
-- title:
--   Twist Det Stab All: fin Part off mem
-- statement:
--   The Twist Det Stab All construction uses the fin Part off mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryDetCharacterEqProdResidueGoodBaseFrame.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryDetCharacterEqProdResidueGoodBaseFrame.lean#L84-L90

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_7f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterProductFormula
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrame
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwistDetStabAll
open Classical GlobalTheory.TwistDetStab
variable {D : D7}

theorem GlobalTheory.TwistDetStabAll.finPart_off_mem (f y : AE D) (hf : f * f = f) (hy : finPart D y ∈ intAE D) :
    finPart D (f + (1 - f) * y) ∈ intAE D := by sorry
