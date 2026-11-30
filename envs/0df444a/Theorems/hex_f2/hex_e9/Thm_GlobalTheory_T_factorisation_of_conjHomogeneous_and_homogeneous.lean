-- Prove2me | Theorems.hex_f2.hex_e9.Thm_GlobalTheory_T_factorisation_of_conjHomogeneous_and_homogeneous
-- name    : GlobalTheory.T.factorisation_of_conjHomogeneous_and_homogeneous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:36:28.480045+00:00
-- url     : https://prove2.me/theorems/f2e966b7-09a1-5e99-a9b0-1d5c28db1b83
-- title:
--   T: factorisation of conj Homogeneous and homogeneous
-- statement:
--   The T construction uses the factorisation of conj Homogeneous and homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FactorisationOfConjHomogeneousAndHomogeneousStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FactorisationOfConjHomogeneousAndHomogeneousStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FactorisationOfConjHomogeneousAndHomogeneous
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_79.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FactorisationOfConjHomogeneousAndHomogeneousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.factorisation_of_conjHomogeneous_and_homogeneous : ∀ (T Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] (l : T → Wp) (l' : T → Wq) (J : T → T → (Wq →L[ℂ] Wp) → (Wq →L[ℂ] Wp)) (A : T → Wq → Wq → Wp) (Bb : T → Wp → Wq → Wp), (∀ y a c (t : ℂ), A y (t • a) c = star t • A y a c) → (∀ x b c (t : ℂ), Bb x (t • b) c = t • Bb x b c) → (∀ x y X c, J x y X c = A y (ContinuousLinearMap.adjoint X (l x)) c) → (∀ x y X c, J x y X c = Bb x (X (l' y)) c) → ∃ OO : Wq →L[ℂ] Wp, ∀ x y X, J x y X = ⟪l x, X (l' y)⟫_ℂ • OO := by sorry
