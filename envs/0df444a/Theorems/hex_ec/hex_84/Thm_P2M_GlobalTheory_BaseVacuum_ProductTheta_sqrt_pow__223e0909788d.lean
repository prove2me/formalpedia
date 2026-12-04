-- Prove2me | Theorems.hex_ec.hex_84.Thm_P2M_GlobalTheory_BaseVacuum_ProductTheta_sqrt_pow__223e0909788d
-- name    : P2M_GlobalTheory_BaseVacuum_ProductTheta_sqrt_pow__223e0909788d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:53.752465+00:00
-- url     : https://prove2.me/theorems/ec846a31-c5bf-5116-b218-65f1f74c0441
-- title:
--   P2 M Global Theory Base Vacuum Product Theta sqrt pow  223e0909788d: P2 M Global Theory Base Vacuum Product Theta sqrt pow  223e0909788d
-- statement:
--   The P2 M Global Theory Base Vacuum Product Theta sqrt pow  223e0909788d construction uses the P2 M Global Theory Base Vacuum Product Theta sqrt pow  223e0909788d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L115-L116

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open scoped BigOperators
open GlobalTheory GlobalTheory.BaseVacuum GlobalTheory.BaseVacuum.ProductTheta
variable (L : PeriodPair) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

theorem P2M_GlobalTheory_BaseVacuum_ProductTheta_sqrt_pow__223e0909788d (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : Real.sqrt (r ^ n) = Real.sqrt r ^ n := by sorry

alias «GlobalTheory».«BaseVacuum».«ProductTheta».«sqrt_pow'» := P2M_GlobalTheory_BaseVacuum_ProductTheta_sqrt_pow__223e0909788d
