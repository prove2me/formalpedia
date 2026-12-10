-- Prove2me | Theorems.hex_f1.hex_6c.Thm_GlobalTheory_SpecialStalk_isDiscreteValuationRing_of_minimal
-- name    : GlobalTheory.SpecialStalk.isDiscreteValuationRing_of_minimal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:01:48.421873+00:00
-- url     : https://prove2.me/theorems/f16c4834-b6cb-50db-a8fa-13c0c2ae4c34
-- title:
--   Special Stalk: is Discrete Valuation Ring of minimal
-- statement:
--   The Special Stalk construction uses the is Discrete Valuation Ring of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingOfMinimal.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingOfMinimal.lean#L30-L44

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingOfMinimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.SpecialStalk

theorem GlobalTheory.SpecialStalk.isDiscreteValuationRing_of_minimal {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] {a : R} (ha : a ≠ 0) (hm : a ∈ maximalIdeal R)
    (h : ∀ P : Ideal R, P.IsPrime → a ∈ P → P = maximalIdeal R) : IsDiscreteValuationRing R := by sorry
