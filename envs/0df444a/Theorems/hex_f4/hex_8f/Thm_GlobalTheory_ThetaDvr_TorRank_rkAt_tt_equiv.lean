-- Prove2me | Theorems.hex_f4.hex_8f.Thm_GlobalTheory_ThetaDvr_TorRank_rkAt_tt_equiv
-- name    : GlobalTheory.ThetaDvr.TorRank.rkAt_tt_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:24:08.827648+00:00
-- url     : https://prove2.me/theorems/f48f5cc1-9c85-5b60-a204-0be3957de629
-- title:
--   Tor Rank: rk At tt equiv
-- statement:
--   The Tor Rank construction uses the rk At tt equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusRankEqRankThetaGroupOfPointPerp.lean#L218-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusRankEqRankThetaGroupOfPointPerp.lean#L218-L242

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulOfValLe
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFrameOne
import Definitions.hex_63.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThNeZero
import Definitions.hex_eb.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKCompEq
import Definitions.hex_74.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbFractionRingOfDominant
import Definitions.hex_7f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupIClosedPointEq
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPerpKerEquivHom
import Definitions.hex_f7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrCentre
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosets
import Definitions.hex_f8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelMapTorsionCharacters
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreePerpLabelKernelWeights
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_0e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsValuationClosure
import Definitions.hex_16.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRankEqRankThetaGroupOfPointPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open IsLocalRing ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor
open GlobalTheory.Poinc GlobalTheory.TorusPart
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8

theorem GlobalTheory.ThetaDvr.TorRank.rkAt_tt_equiv : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (FinalForm : ZHOut ρ M U₀ EE), S.Big → S.Over₀ M U₀ → S.IsEE M U₀ EE → ∀ w : M.Z, ∃ r : ℕ, RkAt FinalForm.G w r ∧ Nonempty (S.TT M w ≃+ (Fin r → ZMod (S.r * S.N))) := by sorry
