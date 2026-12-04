-- Prove2me | Theorems.hex_ea.hex_ad.Thm_P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9
-- name    : P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:24:16.188096+00:00
-- url     : https://prove2.me/theorems/eaaddeda-9ecc-5ce0-b959-9a487d5ac229
-- title:
--   P2 M Formalism L2 Ker le loc P  17cc0f0443b9: P2 M Formalism L2 Ker le loc P  17cc0f0443b9
-- statement:
--   The P2 M Formalism L2 Ker le loc P  17cc0f0443b9 construction uses the P2 M Formalism L2 Ker le loc P  17cc0f0443b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L285-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L285-L286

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9 (M : Submodule (𝓞 E) W) (Q : HeightOneSpectrum (𝓞 E)) {x : W} (hx : x ∈ M) : x ∈ localization₂ Q.asIdeal M := by sorry

alias «Formalism».«L2».«Ker».«le_locP'» := P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9
