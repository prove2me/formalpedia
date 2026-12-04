-- Prove2me | Theorems.hex_ed.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_rep_unique_of_translate
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_rep_unique_of_translate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:27:58.618635+00:00
-- url     : https://prove2.me/theorems/ed486802-99f9-5e57-b345-40fc685c7641
-- title:
--   Local Lattice Bases: class rep unique of translate
-- statement:
--   The Local Lattice Bases construction uses the class rep unique of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L112-L116

import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_rep_unique_of_translate (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (c c' : (D.mem u).C.cls i) (γ : GL (Fin (D.R.N i)) D.host.E)
    (hγ : γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ : (Tf.cls i hi).lev.U)
    (h : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * ((Tf.cls i hi).y c).1 =
      ((Tf.cls i hi).y c').1 * κ.1) : c = c' := by sorry
