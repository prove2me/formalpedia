-- Prove2me | Theorems.hex_ec.hex_d0.Thm_Formalism_L2_SG_Pf_NcS_IntWittAlg_hform_add_left
-- name    : Formalism.L2.SG.Pf.NcS.IntWittAlg.hform_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:40.747977+00:00
-- url     : https://prove2.me/theorems/ecd0ac5b-e222-54fe-87cb-bc5ecca1d1e7
-- title:
--   Int Witt Alg: hform add left
-- statement:
--   The Int Witt Alg construction uses the hform add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L29-L34

import Mathlib
import Definitions.hex_34.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittSt
import Definitions.hex_29.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)

theorem Formalism.L2.SG.Pf.NcS.IntWittAlg.hform_add_left (x y z : Fin n → S) :
    hform s J (x + y) z = hform s J x z + hform s J y z := by sorry
