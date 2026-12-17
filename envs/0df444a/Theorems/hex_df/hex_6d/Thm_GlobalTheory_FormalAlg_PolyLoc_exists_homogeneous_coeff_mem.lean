-- Prove2me | Theorems.hex_df.hex_6d.Thm_GlobalTheory_FormalAlg_PolyLoc_exists_homogeneous_coeff_mem
-- name    : GlobalTheory.FormalAlg.PolyLoc.exists_homogeneous_coeff_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:58.016572+00:00
-- url     : https://prove2.me/theorems/df6d7986-a0e1-5da2-b5cb-8922f2805823
-- title:
--   Poly Loc: exists homogeneous coeff mem
-- statement:
--   The Poly Loc construction uses the exists homogeneous coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsXPowMulSubMemVanishingIdealReduction.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsXPowMulSubMemVanishingIdealReduction.lean#L14-L42

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_ab.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeQuotientClosedImmersionIdealSheafStatement
import Definitions.hex_08.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsXPowMulSubMemVanishingIdealReduction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.FormalAlg GlobalTheory.FormalAlg.PolyLoc
open MvPolynomial

theorem GlobalTheory.FormalAlg.PolyLoc.exists_homogeneous_coeff_mem {σ R : Type} [CommRing R] (J : Ideal R) (i : σ) (g : MvPolynomial σ R)
    (hg : ∀ m, coeff m g ∈ J) : ∃ e : ℕ, ∀ d, e ≤ d → ∃ G : MvPolynomial σ R, G.IsHomogeneous d ∧
      (∀ m, coeff m G ∈ J) ∧ (X i - 1 : MvPolynomial σ R) ∣ G - g := by sorry
