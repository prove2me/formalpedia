-- Prove2me | Theorems.hex_eb.hex_0a.Thm_P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d
-- name    : P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:01.906189+00:00
-- url     : https://prove2.me/theorems/eb0a1a2a-1277-5bd5-87f5-2e277cc6e7ce
-- title:
--   P2 M Positivity Theory Ht Pt Famproj om  le 760c5ea5115d: P2 M Positivity Theory Ht Pt Famproj om  le 760c5ea5115d
-- statement:
--   The P2 M Positivity Theory Ht Pt Famproj om  le 760c5ea5115d construction uses the P2 M Positivity Theory Ht Pt Famproj om  le 760c5ea5115d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L234-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FamprojAlg.lean#L234-L237

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)

theorem P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d : D.om' ≤ D.om := by sorry

alias «PositivityTheory».«HtPt».«Famproj».«om'_le» := P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d
