-- Prove2me | Theorems.hex_e7.hex_c9.Thm_P2M_Formalism_BasicNotions_Examples__shaExample_eq_852d403242c8
-- name    : P2M_Formalism_BasicNotions_Examples__shaExample_eq_852d403242c8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:05:27.307991+00:00
-- url     : https://prove2.me/theorems/e7c9d3d8-f429-5564-b7a9-dc767d286f5d
-- title:
--   P2 M Formalism Basic Notions Examples  sha Example eq 852d403242c8: P2 M Formalism Basic Notions Examples  sha Example eq 852d403242c8
-- statement:
--   The P2 M Formalism Basic Notions Examples  sha Example eq 852d403242c8 construction uses the P2 M Formalism Basic Notions Examples  sha Example eq 852d403242c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L541-L544
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L541-L544

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__shaExample_eq_852d403242c8 (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    shaExample H p e = ((Formalism.GaloisCohomology.shaLen (toyLocalData H p) (e : ℤ)).toNat : ℚ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«shaExample_eq» := P2M_Formalism_BasicNotions_Examples__shaExample_eq_852d403242c8
