-- Prove2me | Theorems.hex_ec.hex_b9.Thm_GlobalTheory_LogKSDiv_GenChange_der_through
-- name    : GlobalTheory.LogKSDiv.GenChange.der_through
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:11.796436+00:00
-- url     : https://prove2.me/theorems/ecb9f95c-3df4-5796-a86a-dc444dbd67f6
-- title:
--   Gen Change: der through
-- statement:
--   The Gen Change construction uses the der through property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointLogKodairaSpencerFrameChange.lean#L81-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointLogKodairaSpencerFrameChange.lean#L81-L101

import Mathlib
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChangeOfTangentFrameStatement
import Definitions.hex_f1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulSymPairMemSpanBalancedTensorsStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenToFunctionFieldInjectiveAndFractionStatement
import Definitions.hex_f1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationPreservedByBaseChangeStatement
import Definitions.hex_c5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisAffineOpenRestrictBasicOpenStatement
import Definitions.hex_e9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericTangentCoefficientsUniqueAffineOpenBasisStatement
import Definitions.hex_bf.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtZeroSectionEigenBlockFlattenedFrameStatement
import Definitions.hex_5d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpenStatement
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffineStatement
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCmOrderActionMatrixOnAffineOpenStatement
import Definitions.hex_8b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLogKodairaSpencerFrameChange
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.GenChange

theorem GlobalTheory.LogKSDiv.GenChange.der_through {k K R RW : Type} [CommRing k] [Field K] [Algebra k K] [CommRing R] [CommRing RW]
    (res : R →+* RW) (ρW : RW →+* K) (f : R) (hf : IsUnit (res f))
    (hloc : ∀ r' : RW, ∃ (r : R) (m : ℕ), r' * res f ^ m = res r)
    (Dl : Derivation ℤ R R) (DlW : Derivation ℤ RW RW) (hc : ∀ r, DlW (res r) = res (Dl r))
    (D : Derivation k K K) (hD : ∀ r, D (ρW (res r)) = ρW (res (Dl r))) :
    ∀ r', D (ρW r') = ρW (DlW r') := by sorry
