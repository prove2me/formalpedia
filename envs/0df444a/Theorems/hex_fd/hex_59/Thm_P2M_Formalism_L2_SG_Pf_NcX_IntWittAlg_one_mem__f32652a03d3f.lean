-- Prove2me | Theorems.hex_fd.hex_59.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f
-- name    : P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:39.494113+00:00
-- url     : https://prove2.me/theorems/fd59003f-df63-511e-b0da-0fcaa000a215
-- title:
--   P2 M Formalism L2 SG Pf Nc X Int Witt Alg one mem  f32652a03d3f: P2 M Formalism L2 SG Pf Nc X Int Witt Alg one mem  f32652a03d3f
-- statement:
--   The P2 M Formalism L2 SG Pf Nc X Int Witt Alg one mem  f32652a03d3f construction uses the P2 M Formalism L2 SG Pf Nc X Int Witt Alg one mem  f32652a03d3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L142-L145

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (O : Subring S)

theorem P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f {n : ℕ} (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) S) i j ∈ O := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcX».«IntWittAlg».«one_mem'» := P2M_Formalism_L2_SG_Pf_NcX_IntWittAlg_one_mem__f32652a03d3f
