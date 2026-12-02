-- Prove2me | Theorems.hex_e7.hex_fa.Thm_GlobalTheory_HeckeP_inclG_mem_KHT_iff
-- name    : GlobalTheory.HeckeP.inclG_mem_KHT_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:13:28.351498+00:00
-- url     : https://prove2.me/theorems/e7fa4481-634f-56a1-872e-28437f85679a
-- title:
--   Hecke P: incl G mem KHT iff
-- statement:
--   The Hecke P construction uses the incl G mem KHT iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySimilitudeIntegralSubgroupCommensuratedFr.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitarySimilitudeIntegralSubgroupCommensuratedFr.lean#L77-L89

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_1a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableConjRangeGLSubringStatement
import Definitions.hex_58.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicIntegersQuotPrimePowOfFiniteDimStatement
import Definitions.hex_9d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePowStatement
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegersStatement
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPiStatement
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.HeckeP
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.HeckeP.inclG_mem_KHT_iff (G : HTGroup p) (r : ℕ) (x : Gp G) :
    inclG G r x ∈ KHT p G.m G.n r G.Fw ↔
      (‖(x.1 : ℚ_[p])‖ ≤ 1 ∧ ‖((x.1⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1) ∧
        ∀ w, x.2 w ∈ GlobalTheory.LKLoc.KintK p (G.Fw w) G.n := by sorry
