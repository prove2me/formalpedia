-- Prove2me | Theorems.hex_e5.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:28:48.647114+00:00
-- url     : https://prove2.me/theorems/e5d65923-c362-5ad1-8fd7-519a7c0edb37
-- title:
--   P2 M Global Theory Companion Theory Ar Root Ht Arch B val inv  0bab5998ece9: P2 M Global Theory Companion Theory Ar Root Ht Arch B val inv  0bab5998ece9
-- statement:
--   The P2 M Global Theory Companion Theory Ar Root Ht Arch B val inv  0bab5998ece9 construction uses the P2 M Global Theory Companion Theory Ar Root Ht Arch B val inv  0bab5998ece9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsAtSmul.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsAtSmul.lean#L65-L68

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
  {z : Sp R ⟶ X}

theorem P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9 {F : Type} [Field F] {z : Sp F ⟶ X} {a : Ω} {r : F} (hr : r ≠ 0) (h : ValAt ξ z a r) :
    ValAt ξ z a⁻¹ r⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«RootHt».«ArchB».«val_inv₀» := P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9
