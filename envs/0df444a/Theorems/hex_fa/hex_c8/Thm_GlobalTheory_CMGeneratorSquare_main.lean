-- Prove2me | Theorems.hex_fa.hex_c8.Thm_GlobalTheory_CMGeneratorSquare_main
-- name    : GlobalTheory.CMGeneratorSquare.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:09:07.965037+00:00
-- url     : https://prove2.me/theorems/fac87790-53bd-52dc-9ee2-7acfc52726a9
-- title:
--   CMGenerator Square: main
-- statement:
--   The CMGenerator Square construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmGeneratorSqQuadraticEq.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmGeneratorSqQuadraticEq.lean#L26-L47

import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmGeneratorSqQuadraticEq
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CMGeneratorSquare
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMGeneratorSquare.main : ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) {a : NumberField.RingOfIntegers E}, a ∈ GlobalTheory.CM.OK H →
    ∃ (u : ℤ) (v : ℤ), a = (↑u : NumberField.RingOfIntegers E) + (↑v : NumberField.RingOfIntegers E) *
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host.w0 H := by sorry
