-- Prove2me | Theorems.hex_ea.hex_11.Thm_GlobalTheory_PinchBasis_app_res
-- name    : GlobalTheory.PinchBasis.app_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:13.414814+00:00
-- url     : https://prove2.me/theorems/ea11ea44-a3bb-4c11-9989-5a9b3c82d535
-- title:
--   Pinch Basis: app res
-- statement:
--   The Pinch Basis construction uses the app res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpens.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackAppOfIsBasisOpens.lean#L24-L27

import Mathlib
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchBasis

theorem GlobalTheory.PinchBasis.app_res {X Y : Scheme.{0}} (f : X ⟶ Y) {W V : Y.Opens} (i : W ⟶ V) (s : Γ(Y, V)) :
    (f.app W).hom ((Y.presheaf.map i.op).hom s) =
      (X.presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op).hom ((f.app V).hom s) := by sorry
