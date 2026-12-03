-- Prove2me | Theorems.hex_f9.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_piU_ne_zero
-- name    : Formalism.L2.GlobalTheoryTheory.piU_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:56.45415+00:00
-- url     : https://prove2.me/theorems/f9b8c0ae-875e-5c65-8ce1-0e9c3419a219
-- title:
--   Global Theory Theory: pi U ne zero
-- statement:
--   The Global Theory Theory construction uses the pi U ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L69-L75

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.piU_ne_zero {D : D7} {H : HermCols D} (aT : ∀ u, AtT D u (H.vT u) (H.Fv u)) (u : D.what₂.Word) :
    conjInt D (aT u).piU ≠ 0 := by sorry
