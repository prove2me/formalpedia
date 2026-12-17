-- Prove2me | Theorems.hex_f4.hex_35.Thm_P2M_GlobalTheory_T_injective_of_finite_of_ringKrullDim_le__3cc5e2286ac2
-- name    : P2M_GlobalTheory_T_injective_of_finite_of_ringKrullDim_le__3cc5e2286ac2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:51.596713+00:00
-- url     : https://prove2.me/theorems/f4355f38-d257-59d3-b180-d574cbb9ea72
-- title:
--   P2 M Global Theory T injective of finite of ring Krull Dim le  3cc5e2286ac2: P2 M Global Theory T injective of finite of ring Krull Dim le  3cc5e2286ac2
-- statement:
--   The P2 M Global Theory T injective of finite of ring Krull Dim le  3cc5e2286ac2 construction uses the P2 M Global Theory T injective of finite of ring Krull Dim le  3cc5e2286ac2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimLeStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimLeStatement.lean#L16-L17

import Mathlib
import Definitions.hex_26.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimLe
import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimLeStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_injective_of_finite_of_ringKrullDim_le__3cc5e2286ac2 : ∀ (A R : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [CommRing R] [IsLocalRing R] (b : A →+* R), b.Finite → ringKrullDim A ≤ ringKrullDim R → Function.Injective b := by sorry

alias «GlobalTheory».«T».«injective_of_finite_of_ringKrullDim_le'» := P2M_GlobalTheory_T_injective_of_finite_of_ringKrullDim_le__3cc5e2286ac2
