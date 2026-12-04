-- Prove2me | Theorems.hex_e1.hex_4f.Thm_GlobalTheory_HeightCounting_SplitPlaceOf_exists_splitPlace
-- name    : GlobalTheory.HeightCounting.SplitPlaceOf.exists_splitPlace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:51.33049+00:00
-- url     : https://prove2.me/theorems/e14fc7e7-e68f-58d6-9c1b-a39f755659ba
-- title:
--   Split Place Of: exists split Place
-- statement:
--   The Split Place Of construction uses the exists split Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSplitPlaceOfIsSplitPlaceCmField.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSplitPlaceOfIsSplitPlaceCmField.lean#L12-L14

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceEq
import Definitions.hex_bf.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceOfIsSplitPlaceCmField
import Theorems.hex_06.hex_91.Thm_GlobalTheory_SplitConjPlace_exists_splitPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SplitPlaceOf

theorem GlobalTheory.HeightCounting.SplitPlaceOf.exists_splitPlace : ∀ (D : D7) (P : PlE D.host), IsSplitPl D.host P →
    ∃ s : SplitPlace D.host.E, s.w = P := by sorry
