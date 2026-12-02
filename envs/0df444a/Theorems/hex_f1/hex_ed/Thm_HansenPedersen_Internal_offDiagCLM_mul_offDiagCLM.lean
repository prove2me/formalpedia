-- Prove2me | Theorems.hex_f1.hex_ed.Thm_HansenPedersen_Internal_offDiagCLM_mul_offDiagCLM
-- name    : HansenPedersen.Internal.offDiagCLM_mul_offDiagCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:48.957302+00:00
-- url     : https://prove2.me/theorems/f1ed8e34-fa74-549f-95d9-69c6b8f4f3a5
-- title:
--   Internal: off Diag CLM mul off Diag CLM
-- statement:
--   The product of two off-diagonal block maps is block diagonal.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L119-L123
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L119-L123

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
omit [CompleteSpace K]

theorem HansenPedersen.Internal.offDiagCLM_mul_offDiagCLM (a b c d : K →L[ℂ] K) :
    offDiagCLM a b * offDiagCLM c d = diagMapCLM (a * d) (b * c) := by sorry
