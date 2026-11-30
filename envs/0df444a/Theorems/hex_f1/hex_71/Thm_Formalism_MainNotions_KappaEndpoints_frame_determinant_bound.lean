-- Prove2me | Theorems.hex_f1.hex_71.Thm_Formalism_MainNotions_KappaEndpoints_frame_determinant_bound
-- name    : Formalism.MainNotions.KappaEndpoints.frame_determinant_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:23:04.953298+00:00
-- url     : https://prove2.me/theorems/f1718bd3-36f3-565b-8aa9-32f8084b00cb
-- title:
--   Kappa Endpoints: frame determinant bound
-- statement:
--   The Kappa Endpoints construction uses the frame determinant bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L2200-L2391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L2200-L2391

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.MainNotions.KappaEndpoints.frame_determinant_bound (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (j : ℕ)
    (hX : Xsp F ≤ Xflag F j ⊔ Isp F.fl F'.fl) (hX' : Xsp F' ≤ Xflag F' j ⊔ Isp F.fl F'.fl)
    (hd : Xflag F j ⊓ Isp F.fl F'.fl = ⊥) (hd' : Xflag F' j ⊓ Isp F.fl F'.fl = ⊥)
    (hQX : t3Q F F' ⊓ Xsp F ≤ Isp F.fl F'.fl) (hQX' : t3Q F F' ⊓ Xsp F' ≤ Isp F.fl F'.fl) :
    (((idx S (t3L Λ F F') (lamOneLattice Λ F F') * idx S (t3BN Λ F F') (t3BD Λ F F')) *
      (idx S (XLam Λ F) ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl))) *
        idx S (XLam Λ F') ((Λ ⊓ toO S (Xflag F' j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl)))) : ℕ) : ℝ) ≤
      latDet S ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Xflag F' j))) := by sorry
