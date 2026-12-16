-- Prove2me | Theorems.hex_ef.hex_27.Thm_GlobalTheory_T_reprModTrivialQuotient_pairing_nondegenerate
-- name    : GlobalTheory.T.reprModTrivialQuotient_pairing_nondegenerate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:22:21.264407+00:00
-- url     : https://prove2.me/theorems/ef277034-38b8-55fc-a3b5-8b547c847c78
-- title:
--   T: repr Mod Trivial Quotient pairing nondegenerate
-- statement:
--   The T construction uses the repr Mod Trivial Quotient pairing nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientPairingNondegenerateStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientPairingNondegenerateStatement.lean#L12-L13

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientPairingNondegenerate
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientPairingNondegenerateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reprModTrivialQuotient_pairing_nondegenerate : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (D : DegData R (maximalIdeal R)) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (N : GlobalTheory.Ex.NumD F) (ν : GlobalTheory.Ex.NumOf D.toPre F N) (n : ℕ), 0 < n → ∀ x : GlobalTheory.SympQ.Qq N n, (∀ y, GlobalTheory.SympQ.wpQ N n x y = 1) → x = 1 := by sorry
