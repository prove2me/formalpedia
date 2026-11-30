-- Prove2me | Theorems.hex_f6.hex_a7.Thm_Formalism_FourierDecayAlt_P_S3x1_subgroupSet_congr
-- name    : Formalism.FourierDecayAlt.P.S3x1.subgroupSet_congr
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:41:57.290212+00:00
-- url     : https://prove2.me/theorems/f6a79eb5-e18e-4c43-9714-b169bbd86f93
-- title:
--   S3x1: subgroup Set congr
-- statement:
--   The S3x1 construction uses the subgroup Set congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointwiseStabiliserParametrisationBijective.lean#L333-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointwiseStabiliserParametrisationBijective.lean#L333-L336

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ad.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointwiseStabiliserParametrisationBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x1
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni upUniG isUpUni_mul isUpUni_inv isUpUni_one isUpUni_det)
open Formalism.FourierDecayAlt.S3
variable {A : Type} {r k : ℕ}
variable [CommRing A]
variable {P : Matrix (Fin k) (Fin k) A → Prop}

theorem Formalism.FourierDecayAlt.P.S3x1.subgroupSet_congr {Q Q' : Matrix (Idx r k) (Idx r k) A → Prop} (h : ∀ x, Q x ↔ Q' x)
    (hQ : IsSubgroupSet Q') : IsSubgroupSet Q := by sorry
