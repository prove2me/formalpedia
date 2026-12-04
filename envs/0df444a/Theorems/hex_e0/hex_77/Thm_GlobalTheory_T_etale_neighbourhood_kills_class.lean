-- Prove2me | Theorems.hex_e0.hex_77.Thm_GlobalTheory_T_etale_neighbourhood_kills_class
-- name    : GlobalTheory.T.etale_neighbourhood_kills_class
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:01.779103+00:00
-- url     : https://prove2.me/theorems/e07739c4-cf29-553e-89ea-b4c21f7df6c2
-- title:
--   T: etale neighbourhood kills class
-- statement:
--   The T construction uses the etale neighbourhood kills class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNeighbourhoodKillsClass.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNeighbourhoodKillsClass.lean#L8-L9

import Mathlib
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIntegerRingAlmostAllPlaces
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNeighbourhoodKillsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_neighbourhood_kills_class : ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], IsUnit (q : B) → ∀ (P : Ideal B) [P.IsMaximal], IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime P)) → ∀ (m i : ℤ), 0 < m → ∀ y : Ht q (sp B) m i, ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra.Etale B D) (Q : Ideal D), Q.IsPrime ∧ Q.comap (algebraMap B D) = P ∧ (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) ∧ pull _ (spMap (algebraMap B D)) _ _ y = 0 := by sorry
