-- Prove2me | Theorems.hex_e9.hex_9c.Thm_P2M_GlobalTheory_SphEis_ColImg_cT_cT__23ccce48063a
-- name    : P2M_GlobalTheory_SphEis_ColImg_cT_cT__23ccce48063a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:08:51.785055+00:00
-- url     : https://prove2.me/theorems/e99c9cf5-7d1e-55e3-8ab3-44d0d67503e8
-- title:
--   P2 M Global Theory Sph Eis Col Img c T c T  23ccce48063a: P2 M Global Theory Sph Eis Col Img c T c T  23ccce48063a
-- statement:
--   The P2 M Global Theory Sph Eis Col Img c T c T  23ccce48063a construction uses the P2 M Global Theory Sph Eis Col Img c T c T  23ccce48063a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L25-L26

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7
import Theorems.hex_d7.hex_cc.Thm_P2M_GlobalTheory_UnitarySplit_cT_cT__65cdfa7a426c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.ColImg
open Formalism.UG (cT_mul cT_one)
variable {S : Type} [CommRing S] (s : S →+* S)

theorem P2M_GlobalTheory_SphEis_ColImg_cT_cT__23ccce48063a (hs : ∀ x, s (s x) = x) {a b : Type} (M : Matrix a b S) : cT s (cT s M) = M := by sorry

alias «GlobalTheory».«SphEis».«ColImg».«cT_cT'» := P2M_GlobalTheory_SphEis_ColImg_cT_cT__23ccce48063a
