-- Prove2me | Theorems.hex_eb.hex_e4.Thm_UpperTheory_V_X_So_hostVanE
-- name    : UpperTheory.V.X.So.hostVanE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:33.747668+00:00
-- url     : https://prove2.me/theorems/ebe423e4-7dde-5492-b7fc-82235706c51e
-- title:
--   So: host Van E
-- statement:
--   The So construction uses the host Van E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoHostVanE.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoHostVanE.lean#L11-L18

import Definitions.hex_35.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoVanEOf
import Definitions.hex_d3.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLineZero
import Definitions.hex_54.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLineNeg
import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_37.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FrameClassOne
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_ab.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoHostVanE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X

theorem UpperTheory.V.X.So.hostVanE : ∀ CK : ℝ, LemmaK CK → GlobalTheory.Published.PoitouTateDuality → LocalFinitenessK → LocalTateDualityK → LocalFiniteness → LocalTateDuality → LocalEulerChar → UnitaryThreeInertia.HostVanE := by sorry
