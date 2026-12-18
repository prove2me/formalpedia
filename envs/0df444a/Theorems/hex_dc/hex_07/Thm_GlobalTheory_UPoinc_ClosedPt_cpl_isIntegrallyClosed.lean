-- Prove2me | Theorems.hex_dc.hex_07.Thm_GlobalTheory_UPoinc_ClosedPt_cpl_isIntegrallyClosed
-- name    : GlobalTheory.UPoinc.ClosedPt.cpl_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:13:50.329124+00:00
-- url     : https://prove2.me/theorems/dc07a174-3e69-57ee-8480-7000b411f13c
-- title:
--   Closed Pt: cpl is Integrally Closed
-- statement:
--   The Closed Pt construction uses the cpl is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBalancedLatticeDataClosedPoint.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBalancedLatticeDataClosedPoint.lean#L29-L39

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
import Definitions.hex_18.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerActionSemiAbelianAlongTraitsOpenStatement
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitCentredClosedPointStatement
import Definitions.hex_c7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserOrderEqOfAssociatedStalkImageStatement
import Definitions.hex_70.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedPosDefFiniteProjectiveLatticeStatement
import Definitions.hex_3e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPointStatement
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletedLocalRingEndomorphismCharacterActStatement
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalHomCompletedStalkToDvrOverTraitStatement
import Definitions.hex_3c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedLatticeDataClosedPoint
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClosedPt

theorem GlobalTheory.UPoinc.ClosedPt.cpl_isIntegrallyClosed : ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (M : RatModel o' Ω) (x : M.Z), IsIntegrallyClosed (M.Z.presheaf.stalk x) → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (j : M.Z.presheaf.stalk x →+* R), IsCpl j → IsIntegrallyClosed R := by sorry
