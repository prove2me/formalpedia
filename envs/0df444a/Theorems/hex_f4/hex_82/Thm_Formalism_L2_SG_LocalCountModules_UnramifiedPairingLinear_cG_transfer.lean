-- Prove2me | Theorems.hex_f4.hex_82.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cG_transfer
-- name    : Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.cG_transfer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:27:32.63725+00:00
-- url     : https://prove2.me/theorems/f4828964-2c09-5940-a911-aae8f79e94a2
-- title:
--   Unramified Pairing Linear: c G transfer
-- statement:
--   The Unramified Pairing Linear construction uses the c G transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L240-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/MulVecSingleApply.lean#L240-L258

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

theorem Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.cG_transfer (hcj : ∀ x, cj (cj x) = x) (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
    (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det) (T T' : E)
    (hG₁ : IsUnit (gramC cj (Z₁.map O.subtype) T T').det)
    (hG₂ : IsUnit (gramC cj (Z₂.map O.subtype) T T').det)
    (hκ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r))
    (Y₁ Y₂ : Ix r → O)
    (hl : lamC (Z₂.map O.subtype) (fun j => (Y₂ (Sum.inl j) : E)) =
      lamC (Z₁.map O.subtype) (fun j => (Y₁ (Sum.inl j) : E)))
    (hl' : lamStarC cj (Z₂.map O.subtype) (fun j => (Y₂ (Sum.inr j) : E)) =
      lamStarC cj (Z₁.map O.subtype) (fun j => (Y₁ (Sum.inr j) : E))) :
    cG O cj Z₂ T T' Y₂ (Sum.inl (Fin.last r)) = cG O cj Z₁ T T' Y₁ (Sum.inl (Fin.last r)) ∧
      cG O cj Z₂ T T' Y₂ (Sum.inr (Fin.last r)) = cG O cj Z₁ T T' Y₁ (Sum.inr (Fin.last r)) := by sorry
