-- Prove2me | Theorems.hex_ee.hex_f7.Thm_CycSplitWork_character_eq_add
-- name    : CycSplitWork.character_eq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:08:04.9203+00:00
-- url     : https://prove2.me/theorems/eef7940b-65fc-44bd-8aa9-74f42ea09688
-- title:
--   Cyc Split Work: character eq add
-- statement:
--   The Cyc Split Work construction uses the character eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L63-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L63-L84

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]

theorem CycSplitWork.character_eq_add {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (σ : Representation L G V) (W C : Subrepresentation σ) (hc : IsCompl W.toSubmodule C.toSubmodule)
    (g : G) : σ.character g = W.toRepresentation.character g + C.toRepresentation.character g := by sorry
