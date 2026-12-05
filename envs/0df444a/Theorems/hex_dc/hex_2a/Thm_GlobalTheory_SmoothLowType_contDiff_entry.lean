-- Prove2me | Theorems.hex_dc.hex_2a.Thm_GlobalTheory_SmoothLowType_contDiff_entry
-- name    : GlobalTheory.SmoothLowType.contDiff_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:58:24.263615+00:00
-- url     : https://prove2.me/theorems/dc2abd60-db9f-5e04-82b5-a5897557b1e7
-- title:
--   Smooth Low Type: cont Diff entry
-- statement:
--   The Smooth Low Type construction uses the cont Diff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLowestKTypeLeSmoothVectors.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLowestKTypeLeSmoothVectors.lean#L36-L41

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothCompactSupportFixLowestKType
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothLowType
open Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.GardingVec
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.SmoothLowType.contDiff_entry {n : ℕ} (i j : Fin n) : ContDiff ℝ ∞ fun x : Matrix (Fin n) (Fin n) ℂ => x i j := by sorry
