-- Prove2me | Theorems.hex_fe.hex_b7.Thm_GlobalTheory_ShFam_AsmCheck_embedding_compat_heq
-- name    : GlobalTheory.ShFam.AsmCheck.embedding_compat_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:13.192525+00:00
-- url     : https://prove2.me/theorems/feb7e229-fb9c-5c35-8bcf-873193975845
-- title:
--   Asm Check: embedding compat heq
-- statement:
--   The Asm Check construction uses the embedding compat heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L181-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L181-L190

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}

theorem GlobalTheory.ShFam.AsmCheck.embedding_compat_heq {B B' : WeightFamilies.Prov D} (hB : B = B') (kL : B.KO →+* D.what₂.LL)
    (h1 : ∀ x : 𝓞 B.KO, kL (x : B.KO) = D.what₂.OtoLL (B.eO x)) (ι : B'.KO →+* ℂ)
    (h2 : ∀ x : 𝓞 B'.KO, D.what₂.embLL (D.what₂.OtoLL (B'.eO x)) = ι (x : B'.KO)) (x : B.KO) (x' : B'.KO)
    (hx : HEq x x') : D.what₂.embLL (kL x) = ι x' := by sorry
