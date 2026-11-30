-- Prove2me | Theorems.hex_f8.hex_e8.Thm_Formalism_L2_FormalSeriesBounds_RF_rename_mem_ZP
-- name    : Formalism.L2.FormalSeriesBounds.RF.rename_mem_ZP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:45:44.656465+00:00
-- url     : https://prove2.me/theorems/f8e84994-3495-4d83-91a3-e8068983e0a5
-- title:
--   RF: rename mem ZP
-- statement:
--   The RF construction uses the rename mem ZP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneIntegral.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/NormOneIntegral.lean#L21-L24

import Definitions.hex_ac.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_BlockMembershipNormOne
import Definitions.hex_58.hex_11.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.RF.rename_mem_ZP {σ τ : Type} (k : σ → τ) {P : MvPolynomial σ C} (h : P ∈ ZP C σ) :
    MvPolynomial.rename k P ∈ ZP C τ := by sorry
