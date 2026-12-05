-- Prove2me | Theorems.hex_ed.hex_a3.Thm_Formalism_L2_KerInert_FrLocB_intAt_prod
-- name    : Formalism.L2.KerInert.FrLocB.intAt_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:31.281356+00:00
-- url     : https://prove2.me/theorems/eda339cb-fee8-5902-a311-610972744997
-- title:
--   Fr Loc B: int At prod
-- statement:
--   The Fr Loc B construction uses the int At prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L223-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FrLocB.lean#L223-L229

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)

theorem Formalism.L2.KerInert.FrLocB.intAt_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IntAt p (f i)) : IntAt p (∏ i ∈ s, f i) := by sorry
