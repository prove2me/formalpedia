-- Prove2me | Theorems.hex_e9.hex_54.Thm_P2M_PositivityTheory_RgHe_SM_one_le_hs__cadf3ae518f6
-- name    : P2M_PositivityTheory_RgHe_SM_one_le_hs__cadf3ae518f6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:05:04.208904+00:00
-- url     : https://prove2.me/theorems/e954ed37-b71a-5348-a563-e15966df1c1b
-- title:
--   P2 M Positivity Theory Rg He SM one le hs  cadf3ae518f6: P2 M Positivity Theory Rg He SM one le hs  cadf3ae518f6
-- statement:
--   The P2 M Positivity Theory Rg He SM one le hs  cadf3ae518f6 construction uses the P2 M Positivity Theory Rg He SM one le hs  cadf3ae518f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L46-L57

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC

theorem P2M_PositivityTheory_RgHe_SM_one_le_hs__cadf3ae518f6 {m : ℕ} {ε : Fin m → Bool} (hm : 1 ≤ m) (g : UJ ε) : 1 ≤ hs (um g) := by sorry

alias «PositivityTheory».«RgHe».«SM».«one_le_hs'» := P2M_PositivityTheory_RgHe_SM_one_le_hs__cadf3ae518f6
