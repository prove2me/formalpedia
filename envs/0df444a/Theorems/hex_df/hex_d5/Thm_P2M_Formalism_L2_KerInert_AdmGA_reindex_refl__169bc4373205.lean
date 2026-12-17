-- Prove2me | Theorems.hex_df.hex_d5.Thm_P2M_Formalism_L2_KerInert_AdmGA_reindex_refl__169bc4373205
-- name    : P2M_Formalism_L2_KerInert_AdmGA_reindex_refl__169bc4373205
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:48.480884+00:00
-- url     : https://prove2.me/theorems/dfd57fc9-8035-5426-b634-251862839b75
-- title:
--   P2 M Formalism L2 Ker Inert Adm GA reindex refl  169bc4373205: P2 M Formalism L2 Ker Inert Adm GA reindex refl  169bc4373205
-- statement:
--   The P2 M Formalism L2 Ker Inert Adm GA reindex refl  169bc4373205 construction uses the P2 M Formalism L2 Ker Inert Adm GA reindex refl  169bc4373205 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L27-L30

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Theorems.hex_05.hex_3b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E]

theorem P2M_Formalism_L2_KerInert_AdmGA_reindex_refl__169bc4373205 {N : ℕ} (J : Matrix (Fin N) (Fin N) E) :
    J.reindex (finCongr (rfl : N = N)) (finCongr (rfl : N = N)) = J := by sorry

alias «Formalism».«L2».«KerInert».«AdmGA».«reindex_refl'» := P2M_Formalism_L2_KerInert_AdmGA_reindex_refl__169bc4373205
