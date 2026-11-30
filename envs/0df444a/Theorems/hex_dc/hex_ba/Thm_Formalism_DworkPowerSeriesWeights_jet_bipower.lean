-- Prove2me | Theorems.hex_dc.hex_ba.Thm_Formalism_DworkPowerSeriesWeights_jet_bipower
-- name    : Formalism.DworkPowerSeriesWeights.jet_bipower
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:03:02.004826+00:00
-- url     : https://prove2.me/theorems/dcbae81f-d168-4994-ab0b-7e90849f0f99
-- title:
--   Dwork Power Series Weights: jet bipower
-- statement:
--   The Dwork Power Series Weights construction uses the jet bipower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ThmAJet.lean#L133-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ThmAJet.lean#L133-L186

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_47.hex_1d.Def_Formalism_GaussJetBounds_StatementE
import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_3c.hex_57.Def_Formalism_GaussJetBounds_GaussJetProofs_PureCrossTermWeight
import Definitions.hex_ed.hex_05.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmRDotAddRight
import Definitions.hex_d9.hex_b4.Def_Formalism_GaussJetBounds_GaussJetProofs_OneLetterRadiusIdentity
import Definitions.hex_73.hex_8a.Def_Formalism_IncomingBounds_WeightIdentities
import Definitions.hex_bf.hex_33.Def_Formalism_GaussJetBounds_OneLetterRadius
import Definitions.hex_2d.hex_4d.Def_Formalism_GaussJetBounds_GaussJetProofs_FrameCoeffMulLin
import Definitions.hex_76.hex_15.Def_Formalism_GaussJetBounds_GaussJetProofs_CapacityLeReachCapacity
import Definitions.hex_91.hex_aa.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.jet_bipower {d : ℕ} [NeZero d] (hde : Even d) {l : ℕ} (hl : 2 ≤ l) {t1 t2 : ZMod d}
    {α β : ℕ} (h : IsBiPower l (Finsupp.single t1 (l ^ α) + Finsupp.single t2 (l ^ β))) :
    t1 ≠ t2 ∧ t1 + (α : ZMod d) = t2 + (β : ZMod d) ∧ Odd (α + β) := by sorry
