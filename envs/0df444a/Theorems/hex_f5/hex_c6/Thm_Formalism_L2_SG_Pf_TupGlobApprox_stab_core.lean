-- Prove2me | Theorems.hex_f5.hex_c6.Thm_Formalism_L2_SG_Pf_TupGlobApprox_stab_core
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.stab_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:09.594309+00:00
-- url     : https://prove2.me/theorems/f5c62140-f9a0-5cbc-9b05-bcd65167b5c2
-- title:
--   Tup Glob Approx: stab core
-- statement:
--   The Tup Glob Approx construction uses the stab core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L93-L107

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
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
variable {K : Type*} [CommRing K]

theorem Formalism.L2.SG.Pf.TupGlobApprox.stab_core {r : ℕ} {P P' Q Q' N kL kR : Matrix (Fin (r + 1)) (Fin (r + 1)) K} {s e : K} (hs : IsUnit s)
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (hkL : IsLo kL) (hkR : IsUp kR)
    (hk : kL * (s • (P * N * Q) - e • Ecorner r) * kR = s • (P * N * Q) - e • Ecorner r) :
    (P' * kL * P) * N * (Q * kR * Q') = N := by sorry
