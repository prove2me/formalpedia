-- Prove2me | Theorems.hex_e5.hex_dc.Thm_GlobalTheory_LatHecke_toLat_injective
-- name    : GlobalTheory.LatHecke.toLat_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:26:35.194173+00:00
-- url     : https://prove2.me/theorems/e5dc93f5-4598-58d8-85c5-d64142ef0ebf
-- title:
--   Lat Hecke: to Lat injective
-- statement:
--   The Lat Hecke construction uses the to Lat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementarySublatticesOfIndexDegreesQBinomial.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ElementarySublatticesOfIndexDegreesQBinomial.lean#L95-L98

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QBinomialSumCardQuotientSubspacesStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementarySublatticesOfIndexDegreesQBinomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatHecke
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] {r : ℕ}
variable [IsFractionRing O K]

theorem GlobalTheory.LatHecke.toLat_injective (L : Lat O K r) : Function.Injective (toLat L) := by sorry
