-- Prove2me | Theorems.hex_ee.hex_ad.Thm_GlobalTheory_CompanionTheory_PerfVB_GenInv_ker_finite
-- name    : GlobalTheory.CompanionTheory.PerfVB.GenInv.ker_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:13:13.649145+00:00
-- url     : https://prove2.me/theorems/eeadbdca-e76e-5c47-99d0-053a825e2b62
-- title:
--   Gen Inv: ker finite
-- statement:
--   The Gen Inv construction uses the ker finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedInverseOfLiftLocal.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedInverseOfLiftLocal.lean#L31-L33

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_2f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximalStatement
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocal
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB GlobalTheory.CompanionTheory.PerfVB.GenInv
variable {A : Type} [CommRing A] {M M' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M']

theorem GlobalTheory.CompanionTheory.PerfVB.GenInv.ker_finite [Module.Finite A M] (σ : M →ₗ[A] A) (v : M) (h : σ v = 1) :
    Module.Finite A (LinearMap.ker σ) := by sorry
