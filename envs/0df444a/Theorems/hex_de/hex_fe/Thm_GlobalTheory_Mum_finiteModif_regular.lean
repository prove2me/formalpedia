-- Prove2me | Theorems.hex_de.hex_fe.Thm_GlobalTheory_Mum_finiteModif_regular
-- name    : GlobalTheory.Mum.finiteModif_regular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:16:33.534481+00:00
-- url     : https://prove2.me/theorems/defebb1e-d351-5517-8dda-821e375ac5a9
-- title:
--   Mum: finite Modif regular
-- statement:
--   The Mum construction uses the finite Modif regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegular.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteModificationIntegralElementsRegular.lean#L67-L77

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_59.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSectionsStatement
import Definitions.hex_cd.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGeneratedSubringLocalisedBasicOpenStatement
import Definitions.hex_4a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenerationIntegralFamilySectionsStatement
import Definitions.hex_bc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubringClosureOfIsIntegralElemAffineOpenLeStatement
import Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteModificationIntegralElementsRegular
import Theorems.hex_90.hex_83.Thm_GlobalTheory_Mum_le_preimage_of_comp_eq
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

theorem GlobalTheory.Mum.finiteModif_regular : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M : Modif R) (n : ℕ) (U : Fin n → M.S.Opens) (b : ∀ m, Γ(Sp (FractionRing R), M.gp ⁻¹ᵁ U m)), (∀ m, IsAffineOpen (U m)) → (∀ m, (M.gp.app (U m)).hom.IsIntegralElem (b m)) → ∃ (M' : Modif R) (h : M'.S ⟶ M.S) (hgp : M'.gp ≫ h = M.gp), IsFinite h ∧ h ≫ M.π = M'.π ∧ ∀ m, ∃ c : Γ(M'.S, h ⁻¹ᵁ U m), (M'.gp.appLE (h ⁻¹ᵁ U m) (M.gp ⁻¹ᵁ U m) (le_preimage_of_comp_eq M.gp M'.gp h hgp (U m))).hom c = b m := by sorry
