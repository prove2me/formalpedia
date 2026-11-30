-- Prove2me | Theorems.hex_f7.hex_61.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_hform_mem
-- name    : Formalism.L2.SG.Pf.NcX.IntWittAlg.hform_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:39:13.685863+00:00
-- url     : https://prove2.me/theorems/f761cd25-a782-5f90-805e-1fcc1dab1e31
-- title:
--   Int Witt Alg: hform mem
-- statement:
--   The Int Witt Alg construction uses the hform mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L150-L152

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
variable (s : S →+* S) (hsO : ∀ z ∈ O, s z ∈ O)
include hsO

theorem Formalism.L2.SG.Pf.NcX.IntWittAlg.hform_mem {n : ℕ} (J : Matrix (Fin n) (Fin n) S) (hJ : ∀ i j, J i j ∈ O) (x y : Fin n → S)
    (hx : ∀ k, x k ∈ O) (hy : ∀ k, y k ∈ O) : hform s J x y ∈ O := by sorry
