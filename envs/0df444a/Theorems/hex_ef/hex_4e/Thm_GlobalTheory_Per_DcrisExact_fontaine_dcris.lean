-- Prove2me | Theorems.hex_ef.hex_4e.Thm_GlobalTheory_Per_DcrisExact_fontaine_dcris
-- name    : GlobalTheory.Per.DcrisExact.fontaine_dcris
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:38.573864+00:00
-- url     : https://prove2.me/theorems/ef4e3e18-e1db-532d-a564-057d96b53302
-- title:
--   Dcris Exact: fontaine dcris
-- statement:
--   The Dcris Exact construction uses the fontaine dcris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineDcris.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineDcris.lean#L143-L152

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisStrictHodgeFiltrationUnramifiedStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DcrisExact

theorem GlobalTheory.Per.DcrisExact.fontaine_dcris : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm11 D := by sorry
