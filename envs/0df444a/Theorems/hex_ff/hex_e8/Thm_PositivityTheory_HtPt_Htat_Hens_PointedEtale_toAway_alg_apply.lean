-- Prove2me | Theorems.hex_ff.hex_e8.Thm_PositivityTheory_HtPt_Htat_Hens_PointedEtale_toAway_alg_apply
-- name    : PositivityTheory.HtPt.Htat.Hens.PointedEtale.toAway_alg_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:16.517969+00:00
-- url     : https://prove2.me/theorems/ffe8b141-2f7e-51e7-a925-bd835a1f992f
-- title:
--   Pointed Etale: to Away alg apply
-- statement:
--   The Pointed Etale construction uses the to Away alg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L166-L167

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
open PositivityTheory.HtPt.Htat.Hens.PointedEtale
attribute [instance] _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.commRing _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.algebra _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.etale
variable {R K}

theorem PositivityTheory.HtPt.Htat.Hens.PointedEtale.toAway_alg_apply (X : PointedEtale R K) (s : X) (hs : IsUnit (X.pt s)) (x : X) :
    (X.toAway s hs).alg x = algebraMap X (Localization.Away s) x := by sorry
