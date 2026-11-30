-- Prove2me | Theorems.hex_e0.hex_9c.Thm_GlobalTheory_LocArith_arithTied
-- name    : GlobalTheory.LocArith.arithTied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:51:53.419515+00:00
-- url     : https://prove2.me/theorems/e09c179a-70a5-5441-9f72-c6aafb7028a5
-- title:
--   Loc Arith: arith Tied
-- statement:
--   The Loc Arith construction uses the arith Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormEqOneOfVEqZero.lean#L122-L123

import Mathlib
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocArith
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocArith.arithTied : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), Formalism.L2.ArithTied P := by sorry
