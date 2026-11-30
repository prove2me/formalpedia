-- Prove2me | Theorems.hex_eb.hex_49.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_pullLE
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_pullLE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:47.998246+00:00
-- url     : https://prove2.me/theorems/eb4993ed-364b-4d59-951d-d32b900af2a7
-- title:
--   Lift: nvl pull LE
-- statement:
--   The Lift construction uses the nvl pull LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L91-L109

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_pullLE {M : LB X} {V : X.Opens} (hM : M.IsLB) (π : X' ⟶ X) {V' : X'.Opens}
    (e : V' ≤ π ⁻¹ᵁ V) (s : SecOn M V) :
    nvl (SecOn.pullLE M π V V' e s) = V' ⊓ π ⁻¹ᵁ nvl s := by sorry
