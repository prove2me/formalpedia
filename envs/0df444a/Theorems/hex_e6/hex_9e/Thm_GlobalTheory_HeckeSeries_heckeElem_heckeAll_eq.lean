-- Prove2me | Theorems.hex_e6.hex_9e.Thm_GlobalTheory_HeckeSeries_heckeElem_heckeAll_eq
-- name    : GlobalTheory.HeckeSeries.heckeElem_heckeAll_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:59:43.054489+00:00
-- url     : https://prove2.me/theorems/e69eb12e-916d-518f-964f-fed46cb59266
-- title:
--   Hecke Series: hecke Elem hecke All eq
-- statement:
--   The Hecke Series construction uses the hecke Elem hecke All eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOperatorAlternatingSeriesIdentity.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOperatorAlternatingSeriesIdentity.lean#L33-L48

import Mathlib
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAlternatingCardElementarySublatticesAboveStatement
import Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOperatorAlternatingSeriesIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
open GlobalTheory GlobalTheory.HeckeSeries
open Classical
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.HeckeSeries.heckeElem_heckeAll_eq {E : Type} [AddCommGroup E] [Module ℂ E] (φ : Lat O K r → E)
    {n k : ℕ} (hk : k ≤ n) (L : Lat O K r) :
    heckeElem k (heckeAll (n - k) φ) L = ∑ M ∈ (subIdx_finite n L).toFinset,
      ((((subElem_finite k L).toFinset.filter (fun M' => M.1 ≤ M'.1)).card : ℂ)) • φ M := by sorry
