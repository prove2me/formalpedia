-- Prove2me | Theorems.hex_fb.hex_1e.Thm_GlobalTheory_Mem_LocalPack_Test_exists_concrete_of_record
-- name    : GlobalTheory.Mem.LocalPack.Test.exists_concrete_of_record
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:52:38.403884+00:00
-- url     : https://prove2.me/theorems/fb1e633f-ee78-5bf7-b869-2c9df3518256
-- title:
--   Test: exists concrete of record
-- statement:
--   The Test construction uses the exists concrete of record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsEmbeddingOfRingTie.lean#L226-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsEmbeddingOfRingTie.lean#L226-L247

import Mathlib
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
import Definitions.hex_42.hex_a0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieAll
import Definitions.hex_46.hex_fa.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieFin
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_64.hex_30.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsiC
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Definitions.hex_11.hex_92.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BlockRatReal
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsEmbeddingOfRingTie
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LocalPack GlobalTheory.Mem.LocalPack.Test
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 32000000

theorem GlobalTheory.Mem.LocalPack.Test.exists_concrete_of_record (D : D7) (L0 : LevelData D) (T : ∀ u : D.what₂.Word, Forms0 D u)
    (hS : Formalism.L2.Herm.StdTied D) (hJ : ∀ u, Joint0 L0 u (T u)) (h0 : ∀ u, LevelZeroCharacterRational T u)
    (hb : ∀ u, ∃ 𝔞 : Ideal (𝓞 D.host.E), (L0 u).Lb ⊔ 𝔞 • Submodule.span (𝓞 D.host.E)
      (dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) D.sp.gram0 (L0 u).Lb) = D.sp.crdLat0 (D.sp.X 0).L0)
    (sc : Scale) : ∃ I ψ hd c, IsConcrete (recC D sc 1 L0 I ψ hd) (gatTiesC D sc 1 L0 I ψ hd) c := by sorry
