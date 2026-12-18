-- Prove2me | Theorems.hex_fc.hex_51.Thm_P2M_GlobalTheory_ChainParts_PartExact_proj___ac4544c626b6
-- name    : P2M_GlobalTheory_ChainParts_PartExact_proj___ac4544c626b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T21:57:29.424954+00:00
-- url     : https://prove2.me/theorems/fc519d4e-cda1-5240-8337-ece3293e4137
-- title:
--   P2 M Global Theory Chain Parts Part Exact proj   ac4544c626b6: P2 M Global Theory Chain Parts Part Exact proj   ac4544c626b6
-- statement:
--   The P2 M Global Theory Chain Parts Part Exact proj   ac4544c626b6 construction uses the P2 M Global Theory Chain Parts Part Exact proj   ac4544c626b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionFunctorLinearExact.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionFunctorLinearExact.lean#L58-L59

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartExact
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ)

theorem P2M_GlobalTheory_ChainParts_PartExact_proj___ac4544c626b6 (M : AM B Λ) (h : eA M c a ≫ eA M c a = eA M c a) : proj c a M h ≫ partι c a M = eA M c a := by sorry

alias «GlobalTheory».«ChainParts».«PartExact».«proj_ι» := P2M_GlobalTheory_ChainParts_PartExact_proj___ac4544c626b6
