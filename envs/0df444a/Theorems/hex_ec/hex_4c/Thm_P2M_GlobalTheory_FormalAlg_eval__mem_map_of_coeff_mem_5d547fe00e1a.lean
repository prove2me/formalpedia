-- Prove2me | Theorems.hex_ec.hex_4c.Thm_P2M_GlobalTheory_FormalAlg_eval__mem_map_of_coeff_mem_5d547fe00e1a
-- name    : P2M_GlobalTheory_FormalAlg_eval__mem_map_of_coeff_mem_5d547fe00e1a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:07.447982+00:00
-- url     : https://prove2.me/theorems/ec4c9ef9-66a3-5b9d-8261-2d8c66821d90
-- title:
--   P2 M Global Theory Formal Alg eval  mem map of coeff mem 5d547fe00e1a: P2 M Global Theory Formal Alg eval  mem map of coeff mem 5d547fe00e1a
-- statement:
--   The P2 M Global Theory Formal Alg eval  mem map of coeff mem 5d547fe00e1a construction uses the P2 M Global Theory Formal Alg eval  mem map of coeff mem 5d547fe00e1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormChartChangeCoeffIdealPow.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormChartChangeCoeffIdealPow.lean#L31-L35

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosProjectiveRelationsStatement
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosGenerateSurjectiveStatement
import Definitions.hex_bd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormChartChangeCoeffIdealPow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
open GlobalTheory GlobalTheory.FormalAlg

theorem P2M_GlobalTheory_FormalAlg_eval__mem_map_of_coeff_mem_5d547fe00e1a {R B σ : Type} [CommRing R] [CommRing B] (φ : R →+* B)
    (J : Ideal R) (F : MvPolynomial σ R) (hF : ∀ m, MvPolynomial.coeff m F ∈ J) (a : σ → B) :
    MvPolynomial.eval₂ φ a F ∈ J.map φ := by sorry

alias «GlobalTheory».«FormalAlg».«eval₂_mem_map_of_coeff_mem» := P2M_GlobalTheory_FormalAlg_eval__mem_map_of_coeff_mem_5d547fe00e1a
