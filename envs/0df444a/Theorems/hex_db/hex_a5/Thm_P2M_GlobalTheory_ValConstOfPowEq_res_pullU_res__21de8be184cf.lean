-- Prove2me | Theorems.hex_db.hex_a5.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
-- name    : P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:40.369124+00:00
-- url     : https://prove2.me/theorems/dba58907-27c1-5e97-977b-815148e83baf
-- title:
--   P2 M Global Theory Val Const Of Pow Eq res pull U res  21de8be184cf: P2 M Global Theory Val Const Of Pow Eq res pull U res  21de8be184cf
-- statement:
--   The P2 M Global Theory Val Const Of Pow Eq res pull U res  21de8be184cf construction uses the P2 M Global Theory Val Const Of Pow Eq res pull U res  21de8be184cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L29-L34

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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

theorem P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf (f : Y ⟶ X) {U V : X.Opens} (k : V ≤ U) {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (x : Γ(X, U)ˣ) :
    res h (pullU f V (res k x)) = res (h.trans (f.preimage_mono k)) (pullU f U x) := by sorry

alias «GlobalTheory».«ValConstOfPowEq».«res_pullU_res'» := P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
