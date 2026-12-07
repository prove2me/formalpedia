-- Prove2me | Theorems.hex_fe.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_SplitDiag_mp_mul__7ed8a4343ea5
-- name    : P2M_GlobalTheory_CompanionTheory_SplitDiag_mp_mul__7ed8a4343ea5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:39.467688+00:00
-- url     : https://prove2.me/theorems/fe2feec7-aa25-52ae-81ab-6774c1bf9046
-- title:
--   P2 M Global Theory Companion Theory Split Diag mp mul  7ed8a4343ea5: P2 M Global Theory Companion Theory Split Diag mp mul  7ed8a4343ea5
-- statement:
--   The P2 M Global Theory Companion Theory Split Diag mp mul  7ed8a4343ea5 construction uses the P2 M Global Theory Companion Theory Split Diag mp mul  7ed8a4343ea5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionDiagonal.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionDiagonal.lean#L52-L54

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_f5.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonal
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitDiag
open Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_SplitDiag_mp_mul__7ed8a4343ea5 (a b : Fˣ) (s : ℂ) : mp (a * b) s = mp a s * mp b s := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitDiag».«mp_mul'» := P2M_GlobalTheory_CompanionTheory_SplitDiag_mp_mul__7ed8a4343ea5
