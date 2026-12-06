-- Prove2me | Theorems.hex_db.hex_67.Thm_GlobalTheory_OrbReindex_cast_finsum_rat
-- name    : GlobalTheory.OrbReindex.cast_finsum_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:03:26.023469+00:00
-- url     : https://prove2.me/theorems/db6781d8-b726-5ead-a382-b35050e8995e
-- title:
--   Orb Reindex: cast finsum rat
-- statement:
--   The Orb Reindex construction uses the cast finsum rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L36-L43

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_b2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqWeightedLatticeOrbitCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
open GlobalTheory GlobalTheory.OrbReindex

theorem GlobalTheory.OrbReindex.cast_finsum_rat {α : Type*} (u : α → ℚ) : ((∑ᶠ a, u a : ℚ) : ℂ) = ∑ᶠ a, ((u a : ℚ) : ℂ) := by sorry
