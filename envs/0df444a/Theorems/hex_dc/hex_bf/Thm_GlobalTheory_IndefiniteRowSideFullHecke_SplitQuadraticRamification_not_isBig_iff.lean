-- Prove2me | Theorems.hex_dc.hex_bf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitQuadraticRamification_not_isBig_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification.not_isBig_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:29.081773+00:00
-- url     : https://prove2.me/theorems/dcbf3635-4fa6-5e16-8fea-1a029db52572
-- title:
--   Split Quadratic Ramification: not is Big iff
-- statement:
--   The Split Quadratic Ramification construction uses the not is Big iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/SplitQuadraticMinSums.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/SplitQuadraticMinSums.lean#L38-L42

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_68.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SplitQuadraticMinSums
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {Dw : Datum H}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification.not_isBig_iff (k : ℕ) (f : Lt1 Dw) : ¬ IsBig k f ↔ IsSmall f ∨ IsSpread k f := by sorry
