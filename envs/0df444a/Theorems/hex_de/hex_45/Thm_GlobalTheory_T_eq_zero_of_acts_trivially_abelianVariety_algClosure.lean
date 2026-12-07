-- Prove2me | Theorems.hex_de.hex_45.Thm_GlobalTheory_T_eq_zero_of_acts_trivially_abelianVariety_algClosure
-- name    : GlobalTheory.T.eq_zero_of_acts_trivially_abelianVariety_algClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:04:16.286131+00:00
-- url     : https://prove2.me/theorems/de453159-a6a8-5ccc-9e3e-80ac9c0eda75
-- title:
--   T: eq zero of acts trivially abelian Variety alg Closure
-- statement:
--   The T construction uses the eq zero of acts trivially abelian Variety alg Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement.lean#L12-L13

import Mathlib
import Definitions.hex_21.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosure
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_07.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_acts_trivially_abelianVariety_algClosure : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → (∃ d : ℕ, 0 < d ∧ SmoothOfRelativeDimension d A.hom) → ∀ (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (F : Type) [Field F] [NumberField F] (O : Type) [CommRing O] [Algebra O F] [IsFractionRing O F] (α : OAct O A) (x : O), (OAct.pullback (spMap (algebraMap K (AlgebraicClosure Ω))) A α).act x = 1 → x = 0 := by sorry
