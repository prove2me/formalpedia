-- Prove2me | Theorems.hex_f2.hex_14.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_not_dvd_condN_of_unram__fdeae0bc2477
-- name    : P2M_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_not_dvd_condN_of_unram__fdeae0bc2477
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:44.483887+00:00
-- url     : https://prove2.me/theorems/f214fa61-d5c4-5a90-9b0d-6b3ba01700d6
-- title:
--   P2 M Formalism Main Notions Global Theory Theory Conductor Divisibility not dvd cond N of unram  fdeae0bc2477: P2 M Formalism Main Notions Global Theory Theory Conductor Divisibility not dvd cond N of
-- statement:
--   The P2 M Formalism Main Notions Global Theory Theory Conductor Divisibility not dvd cond N of unram  fdeae0bc2477 construction uses the P2 M Formalism Main Notions Global Theory Theory Conductor Divisibility not dvd cond N of unram  fdeae0bc2477 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean#L1463-L1464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean#L1463-L1464

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility

theorem P2M_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_not_dvd_condN_of_unram__fdeae0bc2477 (D : D7) (p : ℕ) (h : ZetaZeroFreeRegion.Unram D p) : ¬ p ∣ D.host.condN := by sorry

alias «Formalism».«MainNotions».«GlobalTheoryTheory».«ConductorDivisibility».«not_dvd_condN_of_unram'» := P2M_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_not_dvd_condN_of_unram__fdeae0bc2477
