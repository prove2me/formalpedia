-- Prove2me | Theorems.hex_eb.hex_b5.Thm_GlobalTheory_GenFiniteFibre_eq_bot_of_isField
-- name    : GlobalTheory.GenFiniteFibre.eq_bot_of_isField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:54:46.92333+00:00
-- url     : https://prove2.me/theorems/ebb50b41-b008-5cfe-a1f3-8a5d0cc8b72b
-- title:
--   Gen Finite Fibre: eq bot of is Field
-- statement:
--   The Gen Finite Fibre construction uses the eq bot of is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPreimageGeneric.lean#L13-L19

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre

theorem GlobalTheory.GenFiniteFibre.eq_bot_of_isField {R : Type} [CommRing R] (h : IsField R) (P : Ideal R) [hP : P.IsPrime] :
    P = ⊥ := by sorry
