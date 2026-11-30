-- Prove2me | Theorems.hex_fc.hex_5e.Thm_GlobalTheory_AssocDescent_eq_of_gs_eq
-- name    : GlobalTheory.AssocDescent.eq_of_gs_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:12:57.595268+00:00
-- url     : https://prove2.me/theorems/fc5e3631-6c6d-5124-a569-4315ef28f821
-- title:
--   Assoc Descent: eq of gs eq
-- statement:
--   The Assoc Descent construction uses the eq of gs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L22-L25

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}

theorem GlobalTheory.AssocDescent.eq_of_gs_eq [IsIntegral X] (x : X) (U : X.Opens) (h : x ∈ U) {a b : Γ(X, U)}
    (e : gs (𝟙 X) x U a = gs (𝟙 X) x U b) : a = b := by sorry
