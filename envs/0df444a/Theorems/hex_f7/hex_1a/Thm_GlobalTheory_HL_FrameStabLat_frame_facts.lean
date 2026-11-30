-- Prove2me | Theorems.hex_f7.hex_1a.Thm_GlobalTheory_HL_FrameStabLat_frame_facts
-- name    : GlobalTheory.HL.FrameStabLat.frame_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T07:30:47.258092+00:00
-- url     : https://prove2.me/theorems/f71a899c-e911-41f8-be57-061cc17e017e
-- title:
--   Frame Stab Lat: frame facts
-- statement:
--   The Frame Stab Lat construction uses the frame facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeStabilizerNormalisingSubgroup.lean#L154-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeStabilizerNormalisingSubgroup.lean#L154-L180

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_06.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeStabilizerNormalisingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FrameStabLat
variable {E : Type} [CommRing E] {V : Type} [AddCommGroup V] [Module E V] (O : Subring E)

theorem GlobalTheory.HL.FrameStabLat.frame_facts {m : ℕ} (f : Fin m → V) (hf : LinearIndependent E f) (N : Subgroup (V ≃ₗ[E] V))
    (hN : ∀ n ∈ N, ∃ s : Matrix (Fin m) (Fin m) E, IsUni s ∧ ∀ j, n (f j) = ∑ i, s i j • f i)
    (n : V ≃ₗ[E] V) (hn : n ∈ N) :
    LinearIndependent E (fun b => n (f b)) ∧
      Submodule.span E (Set.range fun b => n (f b)) = Submodule.span E (Set.range f) ∧
      ∀ h ∈ N, ∃ s : Matrix (Fin m) (Fin m) E, IsUni s ∧ ∀ j, h (n (f j)) = ∑ i, s i j • n (f i) := by sorry
