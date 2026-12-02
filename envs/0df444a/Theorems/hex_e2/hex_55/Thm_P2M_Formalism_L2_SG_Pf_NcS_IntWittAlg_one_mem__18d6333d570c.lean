-- Prove2me | Theorems.hex_e2.hex_55.Thm_P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_one_mem__18d6333d570c
-- name    : P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_one_mem__18d6333d570c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:55.287213+00:00
-- url     : https://prove2.me/theorems/e2555e75-a216-52b8-84b5-6f86a37d836a
-- title:
--   P2 M Formalism L2 SG Pf Nc S Int Witt Alg one mem  18d6333d570c: P2 M Formalism L2 SG Pf Nc S Int Witt Alg one mem  18d6333d570c
-- statement:
--   The P2 M Formalism L2 SG Pf Nc S Int Witt Alg one mem  18d6333d570c construction uses the P2 M Formalism L2 SG Pf Nc S Int Witt Alg one mem  18d6333d570c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittAlg.lean#L142-L145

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
variable {S : Type} [CommRing S] (O : Subring S)

theorem P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_one_mem__18d6333d570c {n : ℕ} (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) S) i j ∈ O := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcS».«IntWittAlg».«one_mem'» := P2M_Formalism_L2_SG_Pf_NcS_IntWittAlg_one_mem__18d6333d570c
