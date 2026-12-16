-- Prove2me | Theorems.hex_ed.hex_cc.Thm_GlobalTheory_Mum_exists_finSub_of_isIntegralElem
-- name    : GlobalTheory.Mum.exists_finSub_of_isIntegralElem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:02:45.507143+00:00
-- url     : https://prove2.me/theorems/edcc2590-5668-59ee-89ae-c9d5d9d0cc8e
-- title:
--   Mum: exists fin Sub of is Integral Elem
-- statement:
--   The Mum construction uses the exists fin Sub of is Integral Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegular.lean#L16-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegular.lean#L16-L65

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_59.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
import Definitions.hex_cd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringClosureOfIsIntegralElemAffineOpenLeStatement
import Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_finSub_of_isIntegralElem : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M : Modif R) (n : ℕ) (U : Fin n → M.S.Opens)
    (b : ∀ m, Γ(Sp (FractionRing R), M.gp ⁻¹ᵁ U m)), (∀ m, IsAffineOpen (U m)) →
    (∀ m, (M.gp.app (U m)).hom.IsIntegralElem (b m)) →
    ∃ F : ∀ V : M.S.Opens, Subring Γ(Sp (FractionRing R), M.gp ⁻¹ᵁ V), IsFinSub M.gp F ∧ ∀ m, b m ∈ F (U m) := by sorry
