-- Prove2me | Theorems.hex_e2.hex_07.Thm_Formalism_L2_SG_Pf_PCount_BI_schur_eq
-- name    : Formalism.L2.SG.Pf.PCount.BI.schur_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:12.144003+00:00
-- url     : https://prove2.me/theorems/e20717df-ad86-526b-9c0a-3e6d9c37ad6e
-- title:
--   BI: schur eq
-- statement:
--   The BI construction uses the schur eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeB.lean#L382-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeB.lean#L382-L458

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Matrix
variable {E : Type} [CommRing E] {m : ℕ}

theorem Formalism.L2.SG.Pf.PCount.BI.schur_eq {n s : E} {P X L U : Matrix (Fin (m + 1)) (Fin (m + 1)) E} (hL : Formalism.L2.SG.Pf.AtPt.IsLo L)
    (hU : Formalism.L2.SG.Pf.AtPt.IsUp U) (hP : P = L * X * U)
    (hX : ∀ a : Fin m, X a.castSucc (Fin.last m) = 0 ∧ X (Fin.last m) a.castSucc = 0)
    (hs : X (Fin.last m) (Fin.last m) = s) (Zm : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (hZm : Zm = P + n • (Formalism.L2.SG.Pf.AtPt.Ecorner m : Matrix (Fin (m + 1)) (Fin (m + 1)) E)) (hZu : IsUnit Zm.det) (hYu : IsUnit (hd Zm).det) :
    Zm (Fin.last m) (Fin.last m) - lr Zm ⬝ᵥ ((hd Zm)⁻¹ *ᵥ lc Zm) = s + n := by sorry
