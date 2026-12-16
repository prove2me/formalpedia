-- Prove2me | Theorems.hex_eb.hex_0b.Thm_UpperTheory_Gal_W2_Seed_Arith_EF_apply
-- name    : UpperTheory.Gal.W2.Seed.Arith.EF_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:50.605486+00:00
-- url     : https://prove2.me/theorems/eb0b9733-7ff3-589a-a766-5656e9bf9c88
-- title:
--   Arith: EF apply
-- statement:
--   The Arith construction uses the EF apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/DatumToG.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/DatumToG.lean#L71-L71

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG
import Theorems.hex_52.hex_78.Thm_GlobalTheory_AnArc_EF_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Seed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open UpperTheory.Gal.W2.Seed.Arith
variable (A : Arith E)

theorem UpperTheory.Gal.W2.Seed.Arith.EF_apply (n : ℕ) (x y : Fin n → 𝓞 E) : A.EF n x y = A.trd (∑ i, A.hd n i * x i * A.bar (y i)) := by sorry
