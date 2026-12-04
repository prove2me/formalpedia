-- Prove2me | Theorems.hex_ed.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_natural_translate_adelic_function
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.natural_translate_adelic_function
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:45.901747+00:00
-- url     : https://prove2.me/theorems/edd6f2e8-6d45-534d-a44b-d238ef361d8b
-- title:
--   S0: natural translate adelic function
-- statement:
--   The S0 construction uses the natural translate adelic function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/NaturalTranslateAdelicFunction.lean#L72-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/NaturalTranslateAdelicFunction.lean#L72-L86

import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_42.hex_8f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplexSpanBlockActionStable
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.natural_translate_adelic_function (T : Forms0 D u)
    {g : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D 0 (Nat.zero_le _) → ℂ}
    (hg : g ∈ AdFun T.cls0.lev (embT D))
    (yc yu η : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))) (κ : T.cls0.lev.U)
    (hU : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 * yu.1 = yc.1 * η.1 * κ.1) :
    natTr0 T γ κ (fun s => g yu (T.val0.eY s)) = fun s => g (yc * η) (T.val0.eY s) := by sorry
