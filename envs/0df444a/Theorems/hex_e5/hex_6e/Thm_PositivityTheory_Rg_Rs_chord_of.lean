-- Prove2me | Theorems.hex_e5.hex_6e.Thm_PositivityTheory_Rg_Rs_chord_of
-- name    : PositivityTheory.Rg.Rs.chord_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:28:54.382151+00:00
-- url     : https://prove2.me/theorems/e56ef292-dcf5-5a5d-917e-7824db1d7ac9
-- title:
--   Rs: chord of
-- statement:
--   The Rs construction uses the chord of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PChord.lean#L10-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PChord.lean#L10-L48

import Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
import Definitions.hex_95.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs

theorem PositivityTheory.Rg.Rs.chord_of : ExpTw → SqIntCrit → Chord := by sorry
