-- Prove2me | Theorems.hex_e5.hex_4c.Thm_LateralTheory_EtaleFoundations_EvDeltaPf_sec_sum
-- name    : LateralTheory.EtaleFoundations.EvDeltaPf.sec_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:20:33.765043+00:00
-- url     : https://prove2.me/theorems/e54c1350-ab15-5dd1-8d9c-0af1c386eea1
-- title:
--   Ev Delta Pf: sec sum
-- statement:
--   The Ev Delta Pf construction uses the sec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalDifferentialFormulaHolds.lean#L17-L18

import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvDeltaPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.EvDeltaPf.sec_sum {ι : Type} (s : Finset ι) {F G : Shv R} (f : ι → (F ⟶ G)) (U : Scheme.{0}) (x : Sec F U) : Sec.map (∑ i ∈ s, f i) x = ∑ i ∈ s, Sec.map (f i) x := by sorry
