-- Prove2me | Theorems.hex_f3.hex_3e.Thm_GlobalTheory_alternatingCofaceMapComplex_preadditiveYoneda_exactAt_succ
-- name    : GlobalTheory.alternatingCofaceMapComplex_preadditiveYoneda_exactAt_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:51.900325+00:00
-- url     : https://prove2.me/theorems/f33e5313-b536-5a06-bf18-667a1e660307
-- title:
--   Global Theory: alternating Coface Map Complex preadditive Yoneda exact At succ
-- statement:
--   The Global Theory construction uses the alternating Coface Map Complex preadditive Yoneda exact At succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlternatingCofaceMapComplexPreadditiveYonedaDApp.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlternatingCofaceMapComplexPreadditiveYonedaDApp.lean#L29-L53

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
import Definitions.hex_84.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingCofaceMapComplexPreadditiveYonedaDApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial GlobalTheory.Et
universe v u
open GlobalTheory

theorem GlobalTheory.alternatingCofaceMapComplex_preadditiveYoneda_exactAt_succ : ∀ {C : Type u} [Category.{v} C] [Abelian C] (X : SimplicialObject C) (I : C) [Injective I] (n : ℕ), ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).ExactAt (n + 1) → ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{v}).obj (X.rightOp ⋙ preadditiveYoneda.obj I)).ExactAt (n + 1) := by sorry
