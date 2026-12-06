-- Prove2me | Theorems.hex_e3.hex_80.Thm_GlobalTheory_LoopAct_stabU_map_eq_ofRoots
-- name    : GlobalTheory.LoopAct.stabU_map_eq_ofRoots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:36.355482+00:00
-- url     : https://prove2.me/theorems/e380cefa-6a93-5b27-9a95-c823206e8fcc
-- title:
--   Loop Act: stab U map eq of Roots
-- statement:
--   The Loop Act construction uses the stab U map eq of Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabUMapEqOfRoots.lean#L65-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabUMapEqOfRoots.lean#L65-L90

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_6a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabUMapEqOfRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped Classical
open GlobalTheory GlobalTheory.LoopAct
variable {n m : ℕ}
variable {N : ℕ}

theorem GlobalTheory.LoopAct.stabU_map_eq_ofRoots {K : Type} [Field K] (ψ : K →+* ℂ) (p : Point K N) (x : Matrix (Fin N) (Fin N) ℂ)
    (hx : x ∈ GlobalTheory.LoopV.stabU ((ptMat p).map ψ)) :
    x = GlobalTheory.LoopV.ofRoots (GlobalTheory.LoopV.roots (ptMat p)) (fun q => x q.1.1 q.1.2) := by sorry
