-- Prove2me | Theorems.hex_e9.hex_17.Thm_GlobalTheory_T_kaehler_affineOpen_finite_projective_rank
-- name    : GlobalTheory.T.kaehler_affineOpen_finite_projective_rank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:19:12.330611+00:00
-- url     : https://prove2.me/theorems/e91785ab-fafb-5ca7-8f31-a719c51772b2
-- title:
--   T: kaehler affine Open finite projective rank
-- statement:
--   The T construction uses the kaehler affine Open finite projective rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerAffineOpenFiniteProjectiveRankStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerAffineOpenFiniteProjectiveRankStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRank
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kaehler_affineOpen_finite_projective_rank : ∀ (A : Over (Sp ℂ)) (g : ℕ), SmoothOfRelativeDimension g A.hom → ∀ U : A.left.affineOpens, Module.Finite (Sec (str A) U.1) Ω[Sec (str A) U.1⁄ℂ] ∧ Module.Projective (Sec (str A) U.1) Ω[Sec (str A) U.1⁄ℂ] ∧ ∀ p : PrimeSpectrum (Sec (str A) U.1), Module.rankAtStalk Ω[Sec (str A) U.1⁄ℂ] p = g := by sorry
