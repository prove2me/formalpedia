-- Prove2me | Theorems.hex_fd.hex_c6.Thm_GlobalTheory_UnipFrame_preserves_form_symm
-- name    : GlobalTheory.UnipFrame.preserves_form_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:24.810761+00:00
-- url     : https://prove2.me/theorems/fdc620e2-aab0-5879-a9bb-1964c3ed5411
-- title:
--   Unip Frame: preserves form symm
-- statement:
--   The Unip Frame construction uses the preserves form symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryFrameDual.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryFrameDual.lean#L173-L175

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
  (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1

theorem GlobalTheory.UnipFrame.preserves_form_symm {u v : V} (h : H.h (nE Fr y hy1 u) (nE Fr y hy1 v) = H.h u v) :
    H.h (nE Fr y hy1 v) (nE Fr y hy1 u) = H.h v u := by sorry
