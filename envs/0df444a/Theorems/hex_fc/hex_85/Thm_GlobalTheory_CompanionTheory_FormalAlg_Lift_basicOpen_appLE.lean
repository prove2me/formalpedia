-- Prove2me | Theorems.hex_fc.hex_85.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_appLE
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.basicOpen_appLE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:57:08.73562+00:00
-- url     : https://prove2.me/theorems/fc85c679-c3d6-5bed-bdc4-fa321ded98c6
-- title:
--   Lift: basic Open app LE
-- statement:
--   The Lift construction uses the basic Open app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L58-L61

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

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.basicOpen_appLE (π : X' ⟶ X) {U : X.Opens} {V : X'.Opens} (e : V ≤ π ⁻¹ᵁ U) (r : Γ(X, U)) :
    X'.basicOpen ((π.appLE U V e).hom r) = V ⊓ π ⁻¹ᵁ X.basicOpen r := by sorry
