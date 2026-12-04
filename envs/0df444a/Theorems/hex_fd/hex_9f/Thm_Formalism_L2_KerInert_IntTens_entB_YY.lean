-- Prove2me | Theorems.hex_fd.hex_9f.Thm_Formalism_L2_KerInert_IntTens_entB_YY
-- name    : Formalism.L2.KerInert.IntTens.entB_YY
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:37:06.290191+00:00
-- url     : https://prove2.me/theorems/fd9f831c-94e9-5e3a-9635-4813c10d7ea5
-- title:
--   Int Tens: ent B YY
-- statement:
--   The Int Tens construction uses the ent B YY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L111-L119

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)

theorem Formalism.L2.KerInert.IntTens.entB_YY (I : Fin n') (J : Fin n) (A : Matrix (Fin N') (Fin N) D.host.E)
    (hA : A ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) :
    entB (D := D) eR eC I J A ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D m) (Formalism.MainNotions.StandardLatticesGL3.stdL D m') := by sorry
