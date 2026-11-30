-- Prove2me | Theorems.hex_f8.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_psi_injective
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.psi_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:05:17.444855+00:00
-- url     : https://prove2.me/theorems/f84b43d7-5f83-51e4-a474-cc9e30100140
-- title:
--   Cc: psi injective
-- statement:
--   The Cc construction uses the psi injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L38-L44

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Theorems.hex_3e.hex_4a.Thm_Formalism_HN_PlaceDecomposition_psi_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.psi_injective {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (hdet : G.det ≠ 0) : Function.Injective (psi G) := by sorry
