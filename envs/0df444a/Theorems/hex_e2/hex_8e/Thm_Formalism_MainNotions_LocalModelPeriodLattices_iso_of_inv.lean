-- Prove2me | Theorems.hex_e2.hex_8e.Thm_Formalism_MainNotions_LocalModelPeriodLattices_iso_of_inv
-- name    : Formalism.MainNotions.LocalModelPeriodLattices.iso_of_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:25:09.880687+00:00
-- url     : https://prove2.me/theorems/e28e773d-4e4d-551d-a034-242585de7394
-- title:
--   Local Model Period Lattices: iso of inv
-- statement:
--   The Local Model Period Lattices construction uses the iso of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L1207-L1247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L1207-L1247

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
open Topology MeasureTheory
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.MainNotions.LocalModelPeriodLattices.iso_of_inv (M : Model F E) {m : ℕ} (ZZ ZZ' : M.Mat (m + 1)) (hd : ZZ.Z.det = ZZ'.Z.det)
    (h1 : redV (Ideal.span {ZZ.Z.det}) '' (LinearMap.range ZZ.Z.mulVecLin : Set (Fin (m + 1) → M.R)) =
      redV (Ideal.span {ZZ.Z.det}) '' (LinearMap.range ZZ'.Z.mulVecLin : Set (Fin (m + 1) → M.R)))
    (h2 : redV (Ideal.span {ZZ.Z.det}) (ZZ.Z.adjugate (Fin.last m)) =
      redV (Ideal.span {ZZ.Z.det}) (ZZ'.Z.adjugate (Fin.last m))) : Nonempty (M.Iso ZZ ZZ') := by sorry
