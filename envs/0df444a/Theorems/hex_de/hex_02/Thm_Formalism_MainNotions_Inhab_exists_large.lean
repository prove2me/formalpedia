-- Prove2me | Theorems.hex_de.hex_02.Thm_Formalism_MainNotions_Inhab_exists_large
-- name    : Formalism.MainNotions.Inhab.exists_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:01:56.264288+00:00
-- url     : https://prove2.me/theorems/de025256-2192-56f1-9e64-db36d3c8cc3c
-- title:
--   Inhab: exists large
-- statement:
--   The Inhab construction uses the exists large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLarge.lean#L29-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLarge.lean#L29-L60

import Definitions.hex_fe.hex_13.Def_Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
import Definitions.hex_d2.hex_60.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.Inhab.exists_large (K : TransportedAlt) (out : ℝ → ℝ → Out) :
    ∃ (C : FC) (CH : ℝ), 0 ≤ CH ∧ C.out = out C.T.CP C.Ct ∧ C.GK.Nonneg ∧ 1 ≤ C.Cr ∧ C.Large K CH ∧ C.P.CF = CH ∧
      C.GK.Pr1 = 1 ∧ C.GK.dl1 = 5 ∧ C.GK.dl2 = 4 ∧ C.cX.Ce = 1 ∧ C.cX.err.c6 = 12 ∧ C.cX.err.dig = 3 ∧ C.Cr = 1 ∧
      C.P.CnW = 10 ∧ C.Ct = 401 := by sorry
