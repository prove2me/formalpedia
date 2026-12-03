-- Prove2me | Theorems.hex_fa.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba
-- name    : P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:09.798162+00:00
-- url     : https://prove2.me/theorems/fa6af18c-341a-5539-94f6-f8c8e4b7454c
-- title:
--   P2 M Global Theory Mem Loc Theta D  P   bcd366a60bba: P2 M Global Theory Mem Loc Theta D  P   bcd366a60bba
-- statement:
--   The P2 M Global Theory Mem Loc Theta D  P   bcd366a60bba construction uses the P2 M Global Theory Mem Loc Theta D  P   bcd366a60bba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L121-L127

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ThetaD
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba (g : Per.Gq l) (a : Per.AinfP l) :
    Per.θP l (Per.extP (Per.σA g) a) = Per.σC g (Per.θP l a) := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«θP_σ» := P2M_GlobalTheory_MemLoc_ThetaD__P___bcd366a60bba
