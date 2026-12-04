-- Prove2me | Theorems.hex_e9.hex_e3.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_self__867440a50198
-- name    : P2M_GlobalTheory_ValConstOfPowEq_res_self__867440a50198
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:37.389739+00:00
-- url     : https://prove2.me/theorems/e9e3ec66-c770-50ac-ab09-837a139c1018
-- title:
--   P2 M Global Theory Val Const Of Pow Eq res self  867440a50198: P2 M Global Theory Val Const Of Pow Eq res self  867440a50198
-- statement:
--   The P2 M Global Theory Val Const Of Pow Eq res self  867440a50198 construction uses the P2 M Global Theory Val Const Of Pow Eq res self  867440a50198 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L23-L27

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X Y Z : Scheme.{0}}

theorem P2M_GlobalTheory_ValConstOfPowEq_res_self__867440a50198 {U : X.Opens} (h : U ≤ U) (x : Γ(X, U)ˣ) : res h x = x := by sorry

alias «GlobalTheory».«ValConstOfPowEq».«res_self'» := P2M_GlobalTheory_ValConstOfPowEq_res_self__867440a50198
