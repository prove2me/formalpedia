-- Prove2me | Theorems.hex_df.hex_8b.Thm_GlobalTheory_T_definiteUnitaryRationalPoint_split_finite_infinite
-- name    : GlobalTheory.T.definiteUnitaryRationalPoint_split_finite_infinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:41:24.657245+00:00
-- url     : https://prove2.me/theorems/df8b3d12-b493-5089-9941-3cee81e01503
-- title:
--   T: definite Unitary Rational Point split finite infinite
-- statement:
--   The T construction uses the definite Unitary Rational Point split finite infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryRationalPointSplitFiniteInfiniteStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryRationalPointSplitFiniteInfiniteStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfinite
import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_63.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfiniteStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.definiteUnitaryRationalPoint_split_finite_infinite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), ∀ γ ∈ ratU E n, ∃ γ₀ : UE E n, splitFin E n γ = finPt γ₀ ∧ ∀ v : InfinitePlace E, cEmb v.embedding γ = GeneralLinearGroup.map v.embedding γ₀.1 := by sorry
