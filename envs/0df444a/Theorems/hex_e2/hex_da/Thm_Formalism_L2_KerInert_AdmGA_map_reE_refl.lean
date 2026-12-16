-- Prove2me | Theorems.hex_e2.hex_da.Thm_Formalism_L2_KerInert_AdmGA_map_reE_refl
-- name    : Formalism.L2.KerInert.AdmGA.map_reE_refl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:14:15.893909+00:00
-- url     : https://prove2.me/theorems/e2da9993-cfab-51e2-bdad-413072f91140
-- title:
--   Adm GA: map re E refl
-- statement:
--   The Adm GA construction uses the map re E refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L32-L42

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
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

theorem Formalism.L2.KerInert.AdmGA.map_reE_refl {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)) :
    Lb.map (((Formalism.L2.PairingIndexBounds.F.reE (E := E) (rfl : N = N) : (Fin N → E) ≃ₗ[E] (Fin N → E)) :
      (Fin N → E) →ₗ[E] (Fin N → E)).restrictScalars (𝓞 E)) = Lb := by sorry
