-- Prove2me | Theorems.hex_db.hex_fb.Thm_GlobalTheory_LocM_exists_loc_extA_nat
-- name    : GlobalTheory.LocM.exists_loc_extA_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:16:40.882293+00:00
-- url     : https://prove2.me/theorems/dbfbc59c-9b7a-54d1-b38e-dbaec0517960
-- title:
--   Loc M: exists loc ext A nat
-- statement:
--   The Loc M construction uses the exists loc ext A nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocExtANat.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocExtANat.lean#L9-L13

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocExtANat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM

theorem GlobalTheory.LocM.exists_loc_extA_nat :
    ∀ (D : D7) (N j p : ℕ), ∃ L : ModuliIntegralCharts.Loc D N j p, Nonempty (ModuliIntegralCharts.ExtA D L) := by sorry
