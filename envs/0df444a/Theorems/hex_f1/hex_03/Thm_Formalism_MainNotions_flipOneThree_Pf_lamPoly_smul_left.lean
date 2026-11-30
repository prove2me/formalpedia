-- Prove2me | Theorems.hex_f1.hex_03.Thm_Formalism_MainNotions_flipOneThree_Pf_lamPoly_smul_left
-- name    : Formalism.MainNotions.flipOneThree.Pf.lamPoly_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:32.147432+00:00
-- url     : https://prove2.me/theorems/f1035e59-4e02-5532-a477-42cde9bbd6ce
-- title:
--   Pf: lam Poly smul left
-- statement:
--   The Pf construction uses the lam Poly smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L70-L72

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {S : Type} [Fintype S] {k n : ℕ}
variable (T : MvPolynomial (S × (Bool × (Fin k × Fin n))) K →ₗ[K] MvPolynomial (S × (Fin k × Fin n)) K)

theorem Formalism.MainNotions.flipOneThree.Pf.lamPoly_smul_left (c : K) (V W) : lamPoly T (c • V) W = c • lamPoly T V W := by sorry
