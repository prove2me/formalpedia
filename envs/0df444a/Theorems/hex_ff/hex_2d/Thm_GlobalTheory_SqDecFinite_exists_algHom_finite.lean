-- Prove2me | Theorems.hex_ff.hex_2d.Thm_GlobalTheory_SqDecFinite_exists_algHom_finite
-- name    : GlobalTheory.SqDecFinite.exists_algHom_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:05:33.700622+00:00
-- url     : https://prove2.me/theorems/ff2d2339-c781-502b-b00e-6143236286dd
-- title:
--   Sq Dec Finite: exists alg Hom finite
-- statement:
--   The Sq Dec Finite construction uses the exists alg Hom finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareDecompositionDescendsToFiniteExtension.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareDecompositionDescendsToFiniteExtension.lean#L13-L20

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFinitelyGeneratedStatement
import Definitions.hex_a6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionBaseChangeAlgebraMapStatement
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.SqDecFinite

theorem GlobalTheory.SqDecFinite.exists_algHom_finite (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) (hR : R.FG) :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : Algebra k k₁) (_ : FiniteDimensional k k₁), Nonempty (R →ₐ[k] k₁) := by sorry
