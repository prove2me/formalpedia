-- Prove2me | Theorems.hex_ff.hex_59.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj
-- name    : GroundTheory.Global.RationalSymbol.padicRingEquiv_finiteProj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:40.236199+00:00
-- url     : https://prove2.me/theorems/ff59693e-b0bd-5a31-aee3-dace10d7ab88
-- title:
--   Rational Symbol: padic Ring Equiv finite Proj
-- statement:
--   The Rational Symbol construction uses the padic Ring Equiv finite Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Rational.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Rational.lean#L27-L32

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Definitions.hex_c7.hex_e9.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalCyclotomic
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
attribute [local instance] galCommGroup
local notation "ℚ̄" => AlgebraicClosure ℚ

theorem GroundTheory.Global.RationalSymbol.padicRingEquiv_finiteProj (y : RationalIdeles.positiveSubgroup)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    padicRingEquiv v (finiteProj v (y : IdeleGroup ℚ) : v.adicCompletion ℚ) =
      ((unitAt y v : ℤ_[prime v]) : ℚ_[prime v]) * (prime v : ℚ_[prime v]) ^ (0 : ℕ) := by sorry
