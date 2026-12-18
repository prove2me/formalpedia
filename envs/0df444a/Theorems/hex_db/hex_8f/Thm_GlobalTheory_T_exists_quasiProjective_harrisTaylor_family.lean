-- Prove2me | Theorems.hex_db.hex_8f.Thm_GlobalTheory_T_exists_quasiProjective_harrisTaylor_family
-- name    : GlobalTheory.T.exists_quasiProjective_harrisTaylor_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:11:44.571146+00:00
-- url     : https://prove2.me/theorems/db8fd88b-4ccb-5e56-bd4b-9cb4d4f01848
-- title:
--   T: exists quasi Projective harris Taylor family
-- statement:
--   The T construction uses the exists quasi Projective harris Taylor family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiProjectiveHarrisTaylorFamilyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiProjectiveHarrisTaylorFamilyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiProjectiveHarrisTaylorFamily
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiProjectiveHarrisTaylorFamilyStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_quasiProjective_harrisTaylor_family : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∃ F : RepFam b N, IsQProjOver F.s := by sorry
