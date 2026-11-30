-- Prove2me | Theorems.hex_db.hex_67.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_vecMul_cG
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.vecMul_cG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:06.171448+00:00
-- url     : https://prove2.me/theorems/db67d8c1-0d59-570d-9fbf-eb93c9ce899f
-- title:
--   Unramified Pairing Linear: vec Mul c G
-- statement:
--   The Unramified Pairing Linear construction uses the vec Mul c G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L49-L52

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
  (hu : IsUnit (Z.map O.subtype).det) (T T' : E)
  (hG : IsUnit (gramC cj (Z.map O.subtype) T T').det)
include hG

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.vecMul_cG (Y : Ix r → O) :
    Matrix.vecMul (cG O cj Z T T' Y) (gramC cj (Z.map O.subtype) T T') = fun j => (Y j : E) := by sorry
