-- Prove2me | Theorems.hex_f2.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_lieVal_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeLine.lieVal_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:17:32.60224+00:00
-- url     : https://prove2.me/theorems/f2319ca8-ea5c-57dc-a3da-560d8c283c28
-- title:
--   Hodge Line: lie Val conj
-- statement:
--   The Hodge Line construction uses the lie Val conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptFlagXdeg.lean#L164-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptFlagXdeg.lean#L164-L176

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlagStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLine
open scoped ComplexConjugate
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {z : Spec (CommRingCat.of ℂ) ⟶ X}
variable {Li : Type} [AddCommGroup Li] [Module Ω Li]

theorem GlobalTheory.CompanionTheory.Ar.HodgeLine.lieVal_conj {G : Over X} [GrpObj G] (M : LieModel G ξ Li) {e : Li} {v : epsAt z ⟶ G}
    (h : M.ValAt z e v) : M.ValAt (cj z) e (cjTan v) := by sorry
