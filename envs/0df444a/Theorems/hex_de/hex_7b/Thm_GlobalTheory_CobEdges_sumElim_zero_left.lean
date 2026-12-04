-- Prove2me | Theorems.hex_de.hex_7b.Thm_GlobalTheory_CobEdges_sumElim_zero_left
-- name    : GlobalTheory.CobEdges.sumElim_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:07:02.979644+00:00
-- url     : https://prove2.me/theorems/de7b012e-dc05-5542-b2c1-a930c75cb895
-- title:
--   Cob Edges: sum Elim zero left
-- statement:
--   The Cob Edges construction uses the sum Elim zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L143-L155

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.sumElim_zero_left (a : Fin d →₀ ℕ) :
    Finsupp.sumElim (0 : Fin d →₀ ℕ) a =
      Finsupp.embDomain (Function.Embedding.inr : Fin d ↪ Fin d ⊕ Fin d) a := by sorry
