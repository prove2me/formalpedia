-- Prove2me | Theorems.hex_f0.hex_0d.Thm_P2M_Formalism_L2_SG_Pf_TupGlobApprox_hcv__of_c989a190862c
-- name    : P2M_Formalism_L2_SG_Pf_TupGlobApprox_hcv__of_c989a190862c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:13.462029+00:00
-- url     : https://prove2.me/theorems/f00d56ae-5e72-5dec-9c4c-cb569e0e8af5
-- title:
--   P2 M Formalism L2 SG Pf Tup Glob Approx hcv  of c989a190862c: P2 M Formalism L2 SG Pf Tup Glob Approx hcv  of c989a190862c
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Glob Approx hcv  of c989a190862c construction uses the P2 M Formalism L2 SG Pf Tup Glob Approx hcv  of c989a190862c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MapInvMul.lean#L49-L50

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

theorem P2M_Formalism_L2_SG_Pf_TupGlobApprox_hcv__of_c989a190862c {cv cv' : Fin (r + 1) → K} (hcv : ∀ a, cv a * cv' a = 1) : ∀ a, cv' a * cv a = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupGlobApprox».«hcv'_of» := P2M_Formalism_L2_SG_Pf_TupGlobApprox_hcv__of_c989a190862c
