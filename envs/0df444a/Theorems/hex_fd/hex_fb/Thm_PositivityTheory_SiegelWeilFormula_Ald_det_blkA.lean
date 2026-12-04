-- Prove2me | Theorems.hex_fd.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_Ald_det_blkA
-- name    : PositivityTheory.SiegelWeilFormula.Ald.det_blkA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:24:01.92246+00:00
-- url     : https://prove2.me/theorems/fdfbdd4a-613e-5dea-a339-c483a2059d4a
-- title:
--   Ald: det blk A
-- statement:
--   The Ald construction uses the det blk A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelA.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelA.lean#L43-L45

import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Definitions.hex_71.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.det_blkA {R : Type*} [CommRing R] {N n : ℕ} (h : n + 1 = N) (A : Matrix (Fin n) (Fin n) R) :
    ((Matrix.fromBlocks A 0 0 1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R).submatrix (eI h) (eI h)).det = A.det := by sorry
