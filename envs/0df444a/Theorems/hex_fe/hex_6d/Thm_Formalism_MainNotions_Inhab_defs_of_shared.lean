-- Prove2me | Theorems.hex_fe.hex_6d.Thm_Formalism_MainNotions_Inhab_defs_of_shared
-- name    : Formalism.MainNotions.Inhab.defs_of_shared
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:53.299977+00:00
-- url     : https://prove2.me/theorems/fe6dba93-fe6b-55b3-ad66-93aa8e800346
-- title:
--   Inhab: defs of shared
-- statement:
--   The Inhab construction uses the defs of shared property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmKap.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmKap.lean#L34-L38

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem Formalism.MainNotions.Inhab.defs_of_shared {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : Consts) (Ce : ℝ) {R : Ranks} {sc : Scale}
    {Sc : ℝ} (hR : D.R = R) (hsc : L.sc = sc) (hSc : L.Sc = Sc) (hep : X.ep = epOf Ce R sc)
    (hk : X.kapI = kapIOf R sc Sc K) : EpDef X Ce ∧ KapIDef X K := by sorry
