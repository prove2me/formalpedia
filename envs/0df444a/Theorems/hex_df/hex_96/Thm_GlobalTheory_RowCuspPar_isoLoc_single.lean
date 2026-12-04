-- Prove2me | Theorems.hex_df.hex_96.Thm_GlobalTheory_RowCuspPar_isoLoc_single
-- name    : GlobalTheory.RowCuspPar.isoLoc_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:32:36.312278+00:00
-- url     : https://prove2.me/theorems/df96bb7d-8873-5b5f-8c5b-c91792fd472c
-- title:
--   Row Cusp Par: iso Loc single
-- statement:
--   The Row Cusp Par construction uses the iso Loc single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcPartsTempered.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcPartsTempered.lean#L88-L93

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitLiftOfLiftParam
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcPartsTempered
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_TameLabels_isoLoc_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowCuspPar
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
variable (D : D7)
variable {D}
open GlobalTheory.HeightCounting

theorem GlobalTheory.RowCuspPar.isoLoc_single (p : Part D.naut.CG) (hd : p.d = 1) (w : PlE D.host) :
    isoLoc D.nd D.naut [p] w = D.naut.locG p.π w := by sorry
