-- Prove2me | Theorems.hex_f7.hex_1b.Thm_GlobalTheory_T_formally_unramified_differentials_span
-- name    : GlobalTheory.T.formally_unramified_differentials_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:49:19.631123+00:00
-- url     : https://prove2.me/theorems/f71b260a-0980-5613-b16c-82e756b71576
-- title:
--   T: formally unramified differentials span
-- statement:
--   The T construction uses the formally unramified differentials span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormallyUnramifiedDifferentialsSpan.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormallyUnramifiedDifferentialsSpan.lean#L8-L9

import Mathlib
import Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmHostRankBounds
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_1a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormallyUnramifiedDifferentialsSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formally_unramified_differentials_span : ∀ (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] (B : Subalgebra k K) (B' : Subalgebra k L) (φ : B →+* B'), (∀ x : B, (φ x : L) = algebraMap K L x) → φ.FormallyUnramified → ∀ v ∈ B', ∃ (m : ℕ) (b : Fin m → L) (w : Fin m → K), (∀ j, b j ∈ B' ∧ w j ∈ B) ∧ ι1 (D k L v) = ∑ j, b j • mapDR k K L (ι1 (D k K (w j))) := by sorry
