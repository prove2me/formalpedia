-- Prove2me | Theorems.hex_db.hex_7d.Thm_Formalism_L2_LocGap_Gal_mem_bot_of_fixed
-- name    : Formalism.L2.LocGap.Gal.mem_bot_of_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:51.903715+00:00
-- url     : https://prove2.me/theorems/db7d3b0f-6018-4629-b49a-14b483a65644
-- title:
--   Gal: mem bot of fixed
-- statement:
--   The Gal construction uses the mem bot of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L178-L180

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.L2.LocGap.Gal.mem_bot_of_fixed (g : GQ l) (hg : ∀ x ∈ MaximalUnramifiedExtension l, ‖x‖ ≤ 1 → ‖g x - x ^ l‖ < 1) {x : Om l}
    (hx : x ∈ MaximalUnramifiedExtension l) (h : g x = x) : x ∈ Q0 l := by sorry
