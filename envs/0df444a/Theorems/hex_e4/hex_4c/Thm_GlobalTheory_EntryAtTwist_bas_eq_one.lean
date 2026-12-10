-- Prove2me | Theorems.hex_e4.hex_4c.Thm_GlobalTheory_EntryAtTwist_bas_eq_one
-- name    : GlobalTheory.EntryAtTwist.bas_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:08:30.51119+00:00
-- url     : https://prove2.me/theorems/e44ca398-5d7f-5047-9faa-b3d9a1ea8941
-- title:
--   Entry At Twist: bas eq one
-- statement:
--   The Entry At Twist construction uses the bas eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPrimeParahoricEntriesEqColumnData.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPrimeParahoricEntriesEqColumnData.lean#L10-L12

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_65.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralTwistPrimeEqDeepFiniteSumStatement
import Definitions.hex_bd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalVolumeAgreesRowSubgroupUnitaryStatement
import Definitions.hex_e3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeParahoricEntriesEqColumnData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory GlobalTheory.EntryAtTwist

theorem GlobalTheory.EntryAtTwist.bas_eq_one {R : Ranks} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (s : ℕ) (W : TwData k) (j c : ℕ) (h : j + c = s + 1) : (W.T s R).bas j c h = 1 := by sorry
