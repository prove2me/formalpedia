-- Prove2me | Theorems.hex_df.hex_81.Thm_Formalism_BasicNotions_hypOdd_of_hostHyp
-- name    : Formalism.BasicNotions.hypOdd_of_hostHyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:12:16.095864+00:00
-- url     : https://prove2.me/theorems/df81716e-3b8d-45a2-8fa1-b3c74fb82084
-- title:
--   Basic Notions: hyp Odd of host Hyp
-- statement:
--   The Basic Notions construction uses the hyp Odd of host Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataHost.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataHost.lean#L16-L18

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_34.hex_b0.Def_Formalism_FrobeniusOrbits_DiscrMaximalRealCyclotomic
import Definitions.hex_48.hex_6b.Def_Formalism_FrobeniusOrbits_HostOrbitsPlaces
import Definitions.hex_03.hex_14.Def_Formalism_FrobeniusOrbits_HostDiffSupport
import Definitions.hex_b3.hex_f6.Def_Formalism_FrobeniusOrbits_HostThickExists
import Definitions.hex_ba.hex_8c.Def_Formalism_FrobeniusOrbits_HostOrbitCountSg
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.hypOdd_of_hostHyp {q d : ℕ} (h : HostHyp q d) : HypOdd q d := by sorry
