-- Prove2me | Theorems.hex_de.hex_41.Thm_GlobalTheory_HL_LocDefect_bbne_of_lam_eq
-- name    : GlobalTheory.HL.LocDefect.bbne_of_lam_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T07:33:05.412439+00:00
-- url     : https://prove2.me/theorems/de419338-74d6-47f5-bb1d-67138c719b3e
-- title:
--   Loc Defect: bbne of lam eq
-- statement:
--   The Loc Defect construction uses the bbne of lam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermDefectEqOfLatticeEq.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermDefectEqOfLatticeEq.lean#L14-L20

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumEqOfSameLatticeStatement
import Definitions.hex_63.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermDefectEqOfLatticeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocDefect

theorem GlobalTheory.HL.LocDefect.bbne_of_lam_eq : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ (d d' : LocNG.Datum P) (τ τ' : Term V M r), LocNG.IsTermOver P d τ → LocNG.IsTermOver P d' τ' → τ.abelian₂ = τ'.abelian₂ → (LocNG.BBne (H := H) τ ↔ LocNG.BBne (H := H) τ') := by sorry
