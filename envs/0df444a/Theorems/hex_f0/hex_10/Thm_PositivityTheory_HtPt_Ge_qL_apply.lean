-- Prove2me | Theorems.hex_f0.hex_10.Thm_PositivityTheory_HtPt_Ge_qL_apply
-- name    : PositivityTheory.HtPt.Ge.qL_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:47:27.224395+00:00
-- url     : https://prove2.me/theorems/f010aa54-adf3-58da-bfea-9fd9e0e43ecc
-- title:
--   Ge: q L apply
-- statement:
--   The Ge construction uses the q L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeFrame.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeFrame.lean#L18-L18

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_c4.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)

theorem PositivityTheory.HtPt.Ge.qL_apply (σ : E →+* K) (x : Fin N → A) : qL D σ x = D.q σ x := by sorry
