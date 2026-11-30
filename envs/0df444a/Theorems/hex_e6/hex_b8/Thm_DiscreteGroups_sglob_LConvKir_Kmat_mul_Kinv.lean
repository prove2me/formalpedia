-- Prove2me | Theorems.hex_e6.hex_b8.Thm_DiscreteGroups_sglob_LConvKir_Kmat_mul_Kinv
-- name    : DiscreteGroups.sglob.LConvKir.Kmat_mul_Kinv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:08.234248+00:00
-- url     : https://prove2.me/theorems/e6b88480-183a-56f0-997b-163e232d489c
-- title:
--   LConv Kir: Kmat mul Kinv
-- statement:
--   The LConv Kir construction uses the Kmat mul Kinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L24-L51

import Mathlib
import Definitions.hex_6c.hex_9f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirB
import Definitions.hex_ab.hex_c6.Def_Development_DiscreteGroups_GlobalIrreducibility_KmatMulKinv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.Kmat_mul_Kinv (jj : Fin (m + 1)) (a : Fin (m + 1) → k) (ha : a jj ≠ 0) :
    Kmat jj a * Kinv jj a = 1 := by sorry
