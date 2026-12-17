-- Prove2me | Theorems.hex_ee.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_ChgField_exists_root
-- name    : GlobalTheory.CompanionTheory.Ar.ChgField.exists_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:13:25.598345+00:00
-- url     : https://prove2.me/theorems/eea3d93f-04e7-5c7e-a469-daca92c51fc1
-- title:
--   Chg Field: exists root
-- statement:
--   The Chg Field construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFiniteExtensionPrimes.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFiniteExtensionPrimes.lean#L43-L53

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_4c.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHoldsStatement
import Definitions.hex_41.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrimitiveRootOfLevel
import Definitions.hex_75.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteExtensionPrimes
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChgField

theorem GlobalTheory.CompanionTheory.Ar.ChgField.exists_root (K : Type) [Field K] [CharZero K] (N : ℕ) (hN : N ≠ 0) :
    ∃ (L : Type) (_ : Field L) (j : K →+* L), j.Finite ∧ ∃ ζ : L, IsPrimitiveRoot ζ N := by sorry
