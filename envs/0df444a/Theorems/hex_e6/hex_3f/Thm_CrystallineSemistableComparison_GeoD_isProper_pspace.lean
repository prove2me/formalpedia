-- Prove2me | Theorems.hex_e6.hex_3f.Thm_CrystallineSemistableComparison_GeoD_isProper_pspace
-- name    : CrystallineSemistableComparison.GeoD.isProper_pspace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T02:41:30.526396+00:00
-- url     : https://prove2.me/theorems/e63f9994-300c-56d3-82d1-bcd33a399dbb
-- title:
--   Geo D: is Proper pspace
-- statement:
--   The Geo D construction uses the is Proper pspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/CompactSpaceOfIsProjOver.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/CompactSpaceOfIsProjOver.lean#L17-L28

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_43.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponent
import Definitions.hex_21.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_CompactSpaceOfIsProjOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GeoD
attribute [local instance] MvPolynomial.gradedAlgebra

theorem CrystallineSemistableComparison.GeoD.isProper_pspace (R : Type) [CommRing R] (N : ℕ) : IsProper (PSpace.str R N) := by sorry
