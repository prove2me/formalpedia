-- Prove2me | Theorems.hex_fa.hex_71.Thm_GlobalTheory_Mum_LieTens_finrank_lat_int
-- name    : GlobalTheory.Mum.LieTens.finrank_lat_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:20:14.56233+00:00
-- url     : https://prove2.me/theorems/fa719fb8-2185-512a-8a79-c821961fc13e
-- title:
--   Lie Tens: finrank lat int
-- statement:
--   The Lie Tens construction uses the finrank lat int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieMultiplicityAndRankTensorDataLattice.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieMultiplicityAndRankTensorDataLattice.lean#L70-L71

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_b5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMulStatement
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreeRingOfIntegersOfIsTorsionFreeIntStatement
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_b8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultiplicityAndRankTensorDataLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LieTens
open GlobalTheory.Serre Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable (ρ : 𝓞 E →+* Matrix (Fin r) (Fin r) ℤ)

theorem GlobalTheory.Mum.LieTens.finrank_lat_int : Module.finrank ℤ (Lat ρ) = r := by sorry
