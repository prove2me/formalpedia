-- Prove2me | Theorems.hex_e5.hex_16.Thm_Formalism_L2_DIV_sum_eigProj
-- name    : Formalism.L2.DIV.sum_eigProj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:42.295737+00:00
-- url     : https://prove2.me/theorems/e516bac7-5538-5aee-af0d-7d29a696f61a
-- title:
--   DIV: sum eig Proj
-- statement:
--   The DIV construction uses the sum eig Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RowLatLemmas.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RowLatLemmas.lean#L174-L190

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.Col
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {op : I → Module.End K V}

theorem Formalism.L2.DIV.sum_eigProj [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op) {ι : Type} [Fintype ι]
    (C : ι → (I → K) → Prop) (hex : ∀ i j, i ≠ j → ∀ x, C i x → ¬ C j x) {v : V}
    (hv : v ∈ eigSum op fun x => ∃ i, C i x) : ∑ i, eigProj hc hs (C i) v = v := by sorry
