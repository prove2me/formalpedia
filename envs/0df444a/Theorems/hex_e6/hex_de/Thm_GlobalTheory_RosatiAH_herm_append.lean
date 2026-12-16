-- Prove2me | Theorems.hex_e6.hex_de.Thm_GlobalTheory_RosatiAH_herm_append
-- name    : GlobalTheory.RosatiAH.herm_append
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:55:29.038487+00:00
-- url     : https://prove2.me/theorems/e6de333f-16e3-5c0f-a478-adce2429d495
-- title:
--   Rosati AH: herm append
-- statement:
--   The Rosati AH construction uses the herm append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertRealMultiplication.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertRealMultiplication.lean#L155-L160

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Definitions.hex_a9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformizationStatement
import Definitions.hex_cc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundleStatement
import Definitions.hex_37.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertRealMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RosatiAH
open GlobalTheory.AppellHumbertTrivial
variable {g : ℕ}

theorem GlobalTheory.RosatiAH.herm_append (H : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) (x y x' y' : Fin g → ℂ) :
    hermForm H (Fin.append x y) (Fin.append x' y') =
      hermForm H (Fin.append x 0) (Fin.append x' 0) + hermForm H (Fin.append x 0) (Fin.append 0 y') +
        hermForm H (Fin.append 0 y) (Fin.append x' 0) + hermForm H (Fin.append 0 y) (Fin.append 0 y') := by sorry
