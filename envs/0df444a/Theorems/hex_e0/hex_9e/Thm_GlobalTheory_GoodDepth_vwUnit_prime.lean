-- Prove2me | Theorems.hex_e0.hex_9e.Thm_GlobalTheory_GoodDepth_vwUnit_prime
-- name    : GlobalTheory.GoodDepth.vwUnit_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:00.935128+00:00
-- url     : https://prove2.me/theorems/e09e2407-b4e6-5cbc-affc-54bb5bfffa4e
-- title:
--   Good Depth: vw Unit prime
-- statement:
--   The Good Depth construction uses the vw Unit prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalizedLatticeExponentEqRoundedDepthGoodPlace.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalizedLatticeExponentEqRoundedDepthGoodPlace.lean#L32-L33

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedLatticeExponentEqRoundedDepthGoodPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : HeightOneSpectrum (𝓞 K))

theorem GlobalTheory.GoodDepth.vwUnit_prime {p : ℕ} (hp : p.Prime) (h : plc v ≠ p) : (p : K) ≠ 0 ∧ Formalism.DivisionValues.vw v (p : K) = 0 := by sorry
