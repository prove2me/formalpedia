-- Prove2me | Theorems.hex_dd.hex_7f.Thm_QEC_Coding_BDL26NativeTriangleColors_policy_support_disjoint
-- name    : QEC.Coding.BDL26NativeTriangleColors.policy_support_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:50:50.483261+00:00
-- url     : https://prove2.me/theorems/dd7f893c-17e1-4b35-881a-14c76be8f317
-- title:
--   BDL26 Native Triangle Colors: policy support disjoint
-- statement:
--   The BDL26 Native Triangle Colors construction uses the policy support disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleColors.lean#L74-L82
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleColors.lean#L74-L82

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Definitions.hex_92.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleColors
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleColors
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26BoundedValence
open G
noncomputable section
variable (P : TannerSquarePresentation) (key : Triangle P → ℕ)

theorem QEC.Coding.BDL26NativeTriangleColors.policy_support_disjoint (hk : Function.Injective key) {a b : Triangle P}
    (hne : a≠b) (hc : policyColor P key a=policyColor P key b) :
    Disjoint (triangleSupport P a) (triangleSupport P b) := by sorry
