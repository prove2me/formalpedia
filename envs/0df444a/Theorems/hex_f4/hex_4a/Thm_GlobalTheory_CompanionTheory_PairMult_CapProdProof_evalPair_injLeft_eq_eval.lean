-- Prove2me | Theorems.hex_f4.hex_4a.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_evalPair_injLeft_eq_eval
-- name    : GlobalTheory.CompanionTheory.PairMult.CapProdProof.evalPair_injLeft_eq_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:48:13.945231+00:00
-- url     : https://prove2.me/theorems/f44a62dc-37e5-56bf-ab95-cdfc385e851c
-- title:
--   Cap Prod Proof: eval Pair inj Left eq eval
-- statement:
--   The Cap Prod Proof construction uses the eval Pair inj Left eq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean#L18-L24

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CapProdProof
open Formalism.REAL (GlRel qdet)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PairMult.CapProdProof.evalPair_injLeft_eq_eval (E1 E2 : Fin n → Fin n → Module.End ℂ W) (s : Bool) (z : FreeAlgebra ℂ (Fin n × Fin n)) :
    ev2 E1 E2 (injL s z) = CompanionTheory.D.LK.ev (if s then E1 else E2) z := by sorry
