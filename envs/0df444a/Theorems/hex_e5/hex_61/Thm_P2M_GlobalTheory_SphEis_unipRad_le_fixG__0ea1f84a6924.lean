-- Prove2me | Theorems.hex_e5.hex_61.Thm_P2M_GlobalTheory_SphEis_unipRad_le_fixG__0ea1f84a6924
-- name    : P2M_GlobalTheory_SphEis_unipRad_le_fixG__0ea1f84a6924
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:46:43.876503+00:00
-- url     : https://prove2.me/theorems/e561180a-c714-5d3d-b917-5ac2630dc0f1
-- title:
--   P2 M Global Theory Sph Eis unip Rad le fix G  0ea1f84a6924: P2 M Global Theory Sph Eis unip Rad le fix G  0ea1f84a6924
-- statement:
--   The P2 M Global Theory Sph Eis unip Rad le fix G  0ea1f84a6924 construction uses the P2 M Global Theory Sph Eis unip Rad le fix G  0ea1f84a6924 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicFrameDecompositionSubgroupProperties.lean#L36-L42

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
open GlobalTheory GlobalTheory.SphEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {j m : ℕ}
  {C D : Matrix (Fin n) (Fin j) E} {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}

theorem P2M_GlobalTheory_SphEis_unipRad_le_fixG__0ea1f84a6924 (X : Matrix (Fin n) (Fin j) E) : unipRad σ J X ≤ fixG σ J X := by sorry

alias «GlobalTheory».«SphEis».«unipRad_le_fixG'» := P2M_GlobalTheory_SphEis_unipRad_le_fixG__0ea1f84a6924
