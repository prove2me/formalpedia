-- Prove2me | Theorems.hex_f3.hex_ff.Thm_Formalism_MainNotions_Lnk_thick_iff
-- name    : Formalism.MainNotions.Lnk.thick_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:24:48.130048+00:00
-- url     : https://prove2.me/theorems/f3ff51a7-ef91-5139-9cb8-357a959083e4
-- title:
--   Lnk: thick iff
-- statement:
--   The Lnk construction uses the thick iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1166-L1196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1166-L1196

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData

theorem Formalism.MainNotions.Lnk.thick_iff (D : D7) (T2 : Finset D.R.A) (u0 : D.R.A)
    (hT2 : ∀ h, h ∈ T2 ↔ ∃ s ∈ D.host.T2, h = (D.R.toFrame).dig s) (hu0 : D.host.u0.val = hval D.R.toFrame u0)
    (ρ : E0 × D.R.A) (hρ : InPhi ρ) :
    IsThickAt T2 u0 ρ ↔ gOfM D.R.toFrame ρ ∈ D.host.thickPlaces := by sorry
