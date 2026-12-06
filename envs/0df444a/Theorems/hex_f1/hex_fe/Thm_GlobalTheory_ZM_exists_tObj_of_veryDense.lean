-- Prove2me | Theorems.hex_f1.hex_fe.Thm_GlobalTheory_ZM_exists_tObj_of_veryDense
-- name    : GlobalTheory.ZM.exists_tObj_of_veryDense
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:46.854154+00:00
-- url     : https://prove2.me/theorems/f1fe24c2-2d3e-5a64-944e-157c8bf28f8a
-- title:
--   ZM: exists t Obj of very Dense
-- statement:
--   The ZM construction uses the exists t Obj of very Dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaFamilyFromVeryDensePoints.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaFamilyFromVeryDensePoints.lean#L19-L39

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaSchemeSectionsGoodFibresStatement
import Definitions.hex_95.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyAdditionMorphismThetaLevelStatement
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInversionEndomorphismsThetaLevelFamilyStatement
import Definitions.hex_63.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrincipallyPolarisedOfVeryDenseFibresStatement
import Definitions.hex_87.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSquareLevelWithGivenThetaPointStatement
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM

theorem GlobalTheory.ZM.exists_tObj_of_veryDense : Out.Laws → Out.Laws2 → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (β : o →+* R) (v : Ix g ((n ^ j) ^ 2) → R), VeryDense (objPrimes b Mat κ β v) → ∃ t : TObj g ((n ^ j) ^ 2) J b (spMap β), t.HasTh (𝟙 _) v ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : R →+* K) (t' : TObj g ((n ^ j) ^ 2) J b (spMap x ≫ spMap β)), t'.Shape Mat κ → t'.HasTh (𝟙 _) (fun a => x (v a)) → TMap t' t (spMap x) := by sorry
