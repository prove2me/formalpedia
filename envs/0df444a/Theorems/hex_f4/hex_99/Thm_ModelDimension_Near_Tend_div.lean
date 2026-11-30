-- Prove2me | Theorems.hex_f4.hex_99.Thm_ModelDimension_Near_Tend_div
-- name    : ModelDimension.Near.Tend.div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:35.908907+00:00
-- url     : https://prove2.me/theorems/f4995b76-5254-57f7-871f-a17db54344b6
-- title:
--   Tend: div
-- statement:
--   The Tend construction uses the div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L277-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L277-L313

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}

theorem ModelDimension.Near.Tend.div {a a' : (S →+* K) → K} {b b' : K} (h : Tend V ψ a b) (h' : Tend V ψ a' b') (hb : b' ≠ 0) :
    Tend V ψ (fun ψ' => a ψ' / a' ψ') (b / b') := by sorry
