-- Prove2me | Theorems.hex_ee.hex_5e.Thm_GlobalTheory_LevelSquare_eq_of_isThetaPt
-- name    : GlobalTheory.LevelSquare.eq_of_isThetaPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:13.091083+00:00
-- url     : https://prove2.me/theorems/ee5e27cd-dc37-5361-9b1a-63f7451ab12e
-- title:
--   Level Square: eq of is Theta Pt
-- statement:
--   The Level Square construction uses the eq of is Theta Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelEqOfPowEqOfHasTh.lean#L161-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelEqOfPowEqOfHasTh.lean#L161-L245

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.LevelSquare
open Out

theorem GlobalTheory.LevelSquare.eq_of_isThetaPt (hLaw : Laws) {g n j : ℕ} (hn : Odd n) (hj : 2 ≤ j) {K : Type} [Field K] [IsAlgClosed K]
    (P : PolAV (Sp K)) {y z : Fin (2 * g) → (baseOver (Sp K) ⟶ P.A)} (hy : ∀ i, y i ^ (n ^ j) ^ 2 = 1)
    (hz : ∀ i, z i ^ (n ^ j) ^ 2 = 1) (hk : ∀ i, y i ^ n ^ j = z i ^ n ^ j)
    (span : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ (n ^ j) ^ 2 = 1 →
      ∃ c : Ix g ((n ^ j) ^ 2), linComb y (fun i => (c i).val) = x)
    (hyz : ∀ i i', ∃ c, WeilIs P.A P.L ((n ^ j) ^ 2 : ℕ) (y i) (y i') c ∧ WeilIs P.A P.L ((n ^ j) ^ 2 : ℕ) (z i) (z i') c)
    {v : Ix g ((n ^ j) ^ 2) → Γ((baseOver (Sp K)).left, ⊤)}
    (Hy : IsThetaPt P (n ^ j) (fun a : Ix g ((n ^ j) ^ 2) => linComb y fun i => (a i).val) v)
    (Hz : IsThetaPtOver P (n ^ j) (fun a : Ix g ((n ^ j) ^ 2) => linComb z fun i => (a i).val) v)
    (hv : ∀ a, ∃ c, v (a + (n ^ j / n) • c) ≠ 0) : y = z := by sorry
