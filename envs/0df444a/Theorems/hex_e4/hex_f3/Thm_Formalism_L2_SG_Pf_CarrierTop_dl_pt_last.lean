-- Prove2me | Theorems.hex_e4.hex_f3.Thm_Formalism_L2_SG_Pf_CarrierTop_dl_pt_last
-- name    : Formalism.L2.SG.Pf.CarrierTop.dl_pt_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:25:54.135086+00:00
-- url     : https://prove2.me/theorems/e4f3048b-5318-5719-96c2-4fd5f4179482
-- title:
--   Carrier Top: dl pt last
-- statement:
--   The Carrier Top construction uses the dl pt last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L105-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L105-L151

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.L2.SG.Pf.CarrierTop.dl_pt_last (σ : K →+* ℂ) (w : Point K (r + 1)) (L : List (K × ℕ)) (t : K)
    (hw : w.1 = L ++ [(t, 1)]) (hs : (L.map Prod.snd).sum = r) :
    RealObj.Dl ((ptMat w).map σ) (r + 1) = RealObj.Dl ((ptMat w).map σ) r * σ t ∧ RealObj.Dl ((ptMat w).map σ) r ≠ 0 := by sorry
