-- Prove2me | Theorems.hex_dd.hex_83.Thm_P2M_Formalism_BasicNotions_Examples__examplePrimes_split_841248548f17
-- name    : P2M_Formalism_BasicNotions_Examples__examplePrimes_split_841248548f17
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:24.499172+00:00
-- url     : https://prove2.me/theorems/dd839e3d-a954-5e97-9489-5bc9211518a5
-- title:
--   P2 M Formalism Basic Notions Examples  example Primes split 841248548f17: P2 M Formalism Basic Notions Examples  example Primes split 841248548f17
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Primes split 841248548f17 construction uses the P2 M Formalism Basic Notions Examples  example Primes split 841248548f17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L700-L703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L700-L703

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

theorem P2M_Formalism_BasicNotions_Examples__examplePrimes_split_841248548f17 :
    jacobiSym (-571) 127 = 1 ∧ jacobiSym (-599) 127 = 1 ∧ jacobiSym (-571) 337 = 1 ∧
      jacobiSym (-599) 337 = 1 ∧ ((127 : ℕ) : ZMod 16) = -1 ∧ ((337 : ℕ) : ZMod 16) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«examplePrimes_split» := P2M_Formalism_BasicNotions_Examples__examplePrimes_split_841248548f17
