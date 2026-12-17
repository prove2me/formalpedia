-- Prove2me | Theorems.hex_f4.hex_3c.Thm_Formalism_L2_KerInert_AdmGA_OK_re
-- name    : Formalism.L2.KerInert.AdmGA.OK_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:44.401773+00:00
-- url     : https://prove2.me/theorems/f43c11ad-b596-5f07-9572-672cf10dde05
-- title:
--   Adm GA: OK re
-- statement:
--   The Adm GA construction uses the OK re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L49-L57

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

theorem Formalism.L2.KerInert.AdmGA.OK_re (sp : Spaces R F E) {N n : ℕ} (h : N = n) {J : Matrix (Fin N) (Fin N) E} {a : 𝓞 E}
    {Lb : Submodule (𝓞 E) (Fin N → E)} {y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} (hok : OK sp J a Lb y) :
    OK sp (J.reindex (finCongr h) (finCongr h)) a
      (Lb.map (((Formalism.L2.PairingIndexBounds.F.reE (E := E) h : (Fin N → E) ≃ₗ[E] (Fin n → E)) :
        (Fin N → E) →ₗ[E] (Fin n → E)).restrictScalars (𝓞 E)))
      (Formalism.L2.PairingIndexBounds.F.reGL (R := E ⊗[F] FiniteAdeleRing (𝓞 F) F) (finCongr h) y) := by sorry
