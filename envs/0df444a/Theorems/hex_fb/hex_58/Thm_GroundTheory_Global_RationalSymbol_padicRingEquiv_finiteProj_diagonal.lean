-- Prove2me | Theorems.hex_fb.hex_58.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj_diagonal
-- name    : GroundTheory.Global.RationalSymbol.padicRingEquiv_finiteProj_diagonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:47.008132+00:00
-- url     : https://prove2.me/theorems/fb5866e6-7b65-5345-aeb0-5c2f6049f942
-- title:
--   Rational Symbol: padic Ring Equiv finite Proj diagonal
-- statement:
--   The Rational Symbol construction uses the padic Ring Equiv finite Proj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L85-L89

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]

theorem GroundTheory.Global.RationalSymbol.padicRingEquiv_finiteProj_diagonal (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℚˣ) :
    padicRingEquiv v (finiteProj v (diagonal ℚ a) : v.adicCompletion ℚ) = ((a : ℚ) : ℚ_[prime v]) := by sorry
