-- Prove2me | Theorems.hex_f6.hex_9b.Thm_P2M_PI_IwaMeasEx_LP_map_val_mul__3797ea9f6e4c
-- name    : P2M_PI_IwaMeasEx_LP_map_val_mul__3797ea9f6e4c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:32.491566+00:00
-- url     : https://prove2.me/theorems/f69bef5b-1932-5464-aa1b-2fa618ec439e
-- title:
--   P2 M PI Iwa Meas Ex LP map val mul  3797ea9f6e4c: P2 M PI Iwa Meas Ex LP map val mul  3797ea9f6e4c
-- statement:
--   The P2 M PI Iwa Meas Ex LP map val mul  3797ea9f6e4c construction uses the P2 M PI Iwa Meas Ex LP map val mul  3797ea9f6e4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviHaarMeasureExists.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviHaarMeasureExists.lean#L15-L20

import Definitions.hex_d2.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulInvLevAMem
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
import Mathlib
import Definitions.hex_73.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviHaarMeasureExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory Topology Set
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {X : CData} {n₀ : ℕ} {A : ℝ} {J : ℕ}

theorem P2M_PI_IwaMeasEx_LP_map_val_mul__3797ea9f6e4c {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (K : Subgroup G) (g : K) (α : Measure K) :
    (α.map (fun x => g * x)).map Subtype.val = (α.map Subtype.val).map (fun x => (g : G) * x) := by sorry

alias «PI».«IwaMeasEx».«LP».«map_val_mul'» := P2M_PI_IwaMeasEx_LP_map_val_mul__3797ea9f6e4c
