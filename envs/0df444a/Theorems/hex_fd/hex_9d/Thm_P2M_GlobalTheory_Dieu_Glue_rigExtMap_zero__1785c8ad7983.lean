-- Prove2me | Theorems.hex_fd.hex_9d.Thm_P2M_GlobalTheory_Dieu_Glue_rigExtMap_zero__1785c8ad7983
-- name    : P2M_GlobalTheory_Dieu_Glue_rigExtMap_zero__1785c8ad7983
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:30:39.656906+00:00
-- url     : https://prove2.me/theorems/fd9df01d-285d-5643-a6aa-2eb8290d7a95
-- title:
--   P2 M Global Theory Dieu Glue rig Ext Map zero  1785c8ad7983: P2 M Global Theory Dieu Glue rig Ext Map zero  1785c8ad7983
-- statement:
--   The P2 M Global Theory Dieu Glue rig Ext Map zero  1785c8ad7983 construction uses the P2 M Global Theory Dieu Glue rig Ext Map zero  1785c8ad7983 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L51-L54

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzEtDualOfIso
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomConnectedFactorThroughPartStatement
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPartStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtale
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Glue
variable {p : ℕ}
variable [Fact p.Prime] {P : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop} (B : Base p P)
  {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem P2M_GlobalTheory_Dieu_Glue_rigExtMap_zero__1785c8ad7983 {X Y : PDivGroup p k} : rigExtMap (0 : X ⟶ Y) = 0 := by sorry

alias «GlobalTheory».«Dieu».«Glue».«rigExtMap_zero'» := P2M_GlobalTheory_Dieu_Glue_rigExtMap_zero__1785c8ad7983
