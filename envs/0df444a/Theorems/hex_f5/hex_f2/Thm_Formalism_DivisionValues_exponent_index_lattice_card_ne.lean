-- Prove2me | Theorems.hex_f5.hex_f2.Thm_Formalism_DivisionValues_exponent_index_lattice_card_ne
-- name    : Formalism.DivisionValues.exponent_index_lattice.card_ne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:32:19.05781+00:00
-- url     : https://prove2.me/theorems/f5f2c804-0c11-4d50-8408-28e4ad6ab56f
-- title:
--   exponent index lattice: card ne
-- statement:
--   The exponent index lattice construction uses the card ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/AuxStatement14.lean#L468-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/AuxStatement14.lean#L468-L469

import Mathlib
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_a1.hex_4f.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_RatHerm
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_b9.hex_0e.Def_Lemmata_HermitianVanishing_KeyZero
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open exponent_index_lattice RationalHermitianForm
open Formalism.DivisionValues.exponent_index_lattice
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {Γ : Type} [Group Γ] [Fintype Γ] (ρ : Γ →* Module.End K V)

theorem Formalism.DivisionValues.exponent_index_lattice.card_ne : (Fintype.card Γ : K) ≠ 0 := by sorry
