-- Prove2me | Theorems.hex_ef.hex_46.Thm_PositivityTheory_Xgn_JetKernelRank_linalg
-- name    : PositivityTheory.Xgn.JetKernelRank.linalg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:57:38.460155+00:00
-- url     : https://prove2.me/theorems/ef46fbc0-ae33-52ce-8c98-3922a601cd21
-- title:
--   Jet Kernel Rank: linalg
-- statement:
--   The Jet Kernel Rank construction uses the linalg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankMultiplicationCharP.lean#L422-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankMultiplicationCharP.lean#L422-L460

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open TensorProduct TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {B : Type} [CommRing B] [Algebra k B]

theorem PositivityTheory.Xgn.JetKernelRank.linalg {d : ℕ} (M N P : Matrix (Fin d) (Fin d) k)
    (T : ((Fin d → k) × (Fin d → k)) →ₗ[k] ((Fin d → k) × (Fin d → k)))
    (hT : ∀ y, T y = (M.mulVec y.1, N.transpose.mulVec y.2 - P.transpose.mulVec y.1)) :
    ∃ (r s : ℕ) (u : Fin s → Fin d → k) (v : Fin r → Fin d → k), LinearIndependent k u ∧ LinearIndependent k v ∧
      (∀ j, M.mulVec (u j) = 0) ∧ (∀ i, N.mulVec (v i) = 0) ∧ (∀ i j, u j ⬝ᵥ P.mulVec (v i) = 0) ∧
      Module.finrank k (LinearMap.ker T) ≤ r + s := by sorry
