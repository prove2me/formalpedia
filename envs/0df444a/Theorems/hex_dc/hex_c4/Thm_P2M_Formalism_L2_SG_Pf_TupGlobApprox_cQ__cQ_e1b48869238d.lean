-- Prove2me | Theorems.hex_dc.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_TupGlobApprox_cQ__cQ_e1b48869238d
-- name    : P2M_Formalism_L2_SG_Pf_TupGlobApprox_cQ__cQ_e1b48869238d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:11.526948+00:00
-- url     : https://prove2.me/theorems/dcc4092d-7f80-561d-85a6-775b0d6373c8
-- title:
--   P2 M Formalism L2 SG Pf Tup Glob Approx c Q  c Q e1b48869238d: P2 M Formalism L2 SG Pf Tup Glob Approx c Q  c Q e1b48869238d
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Glob Approx c Q  c Q e1b48869238d construction uses the P2 M Formalism L2 SG Pf Tup Glob Approx c Q  c Q e1b48869238d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L74-L78

import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Definitions.hex_ff.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {E : Type*} [Field E] {K : Type*} [CommRing K] (ψ : E →+* K) {r : ℕ}
variable {cv cv' : Fin (r + 1) → K} (hcv : ∀ a, cv a * cv' a = 1) {L₁ U₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  (hL₁ : IsLo L₁) (hU₁ : IsUp U₁)
include hcv hL₁ hU₁

theorem P2M_Formalism_L2_SG_Pf_TupGlobApprox_cQ__cQ_e1b48869238d : cQ' ψ cv' U₁ * cQ ψ cv U₁ = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupGlobApprox».«cQ'_cQ» := P2M_Formalism_L2_SG_Pf_TupGlobApprox_cQ__cQ_e1b48869238d
