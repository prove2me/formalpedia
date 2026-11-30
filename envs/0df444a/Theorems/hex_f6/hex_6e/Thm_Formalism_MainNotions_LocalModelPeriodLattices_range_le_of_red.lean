-- Prove2me | Theorems.hex_f6.hex_6e.Thm_Formalism_MainNotions_LocalModelPeriodLattices_range_le_of_red
-- name    : Formalism.MainNotions.LocalModelPeriodLattices.range_le_of_red
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:25:41.292396+00:00
-- url     : https://prove2.me/theorems/f66e1c7f-bff6-58e5-aeec-720a9e2a245e
-- title:
--   Local Model Period Lattices: range le of red
-- statement:
--   The Local Model Period Lattices construction uses the range le of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L1152-L1175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L1152-L1175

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
variable {A : Type} [CommRing A]

theorem Formalism.MainNotions.LocalModelPeriodLattices.range_le_of_red {n : ℕ} (Z Z' : Matrix (Fin n) (Fin n) A)
    (h : redV (Ideal.span {Z'.det}) '' (LinearMap.range Z.mulVecLin : Set (Fin n → A)) ⊆
      redV (Ideal.span {Z'.det}) '' (LinearMap.range Z'.mulVecLin : Set (Fin n → A))) :
    LinearMap.range Z.mulVecLin ≤ LinearMap.range Z'.mulVecLin := by sorry
