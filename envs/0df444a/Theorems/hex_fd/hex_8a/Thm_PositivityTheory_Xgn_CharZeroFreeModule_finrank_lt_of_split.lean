-- Prove2me | Theorems.hex_fd.hex_8a.Thm_PositivityTheory_Xgn_CharZeroFreeModule_finrank_lt_of_split
-- name    : PositivityTheory.Xgn.CharZeroFreeModule.finrank_lt_of_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:22:08.605879+00:00
-- url     : https://prove2.me/theorems/fd8a8905-7885-45a4-9258-acdc88978014
-- title:
--   Char Zero Free Module: finrank lt of split
-- statement:
--   The Char Zero Free Module construction uses the finrank lt of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L71-L76

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]

theorem PositivityTheory.Xgn.CharZeroFreeModule.finrank_lt_of_split {S T : Submodule k[X] M} [IsSimpleModule k[X] S]
    (e : M ≃ₗ[k[X]] S × T) : Module.finrank k T < Module.finrank k M := by sorry
