-- Prove2me | Theorems.hex_db.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_det_int_of_std
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.det_int_of_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:34.293531+00:00
-- url     : https://prove2.me/theorems/dbd4cef0-d8f9-5d09-bbbb-e5edfacf2f30
-- title:
--   Rest C: det int of std
-- statement:
--   The Rest C construction uses the det int of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L202-L210

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.det_int_of_std {N : ℕ} {M : Matrix (Fin N) (Fin N) D.host.E}
    (hM : ∀ v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N, M.mulVec v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N) : M.det ∈ (1 : IdE D) := by sorry
