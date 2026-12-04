-- Prove2me | Theorems.hex_f0.hex_f6.Thm_Formalism_L2_Ker_relIndex_ne_zero_of_cover
-- name    : Formalism.L2.Ker.relIndex_ne_zero_of_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:24:15.840991+00:00
-- url     : https://prove2.me/theorems/f0f6b715-d8d8-501e-a8b1-9bcde0871e68
-- title:
--   Ker: rel Index ne zero of cover
-- statement:
--   The Ker construction uses the rel Index ne zero of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L859-L876
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L859-L876

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.L2.Ker.relIndex_ne_zero_of_cover {G : Type} [AddCommGroup G] (H K : AddSubgroup G) (R : Set G) (hR : R.Finite)
    (h : ∀ x ∈ K, ∃ ρ ∈ R, x - ρ ∈ H) : H.relIndex K ≠ 0 := by sorry
