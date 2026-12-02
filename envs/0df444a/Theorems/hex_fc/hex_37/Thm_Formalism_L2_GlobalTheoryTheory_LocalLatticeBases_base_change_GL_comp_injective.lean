-- Prove2me | Theorems.hex_fc.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_base_change_GL_comp_injective
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.base_change_GL_comp_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:22:38.61805+00:00
-- url     : https://prove2.me/theorems/fc3759a2-f064-50fa-9948-0a1eb893c0d8
-- title:
--   Local Lattice Bases: base change GL comp injective
-- statement:
--   The Local Lattice Bases construction uses the base change GL comp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L79-L84

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.base_change_GL_comp_injective {A B C D' : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D'] {m : ℕ}
    (ι : A →+* B) (ψ : B →+* C) (φ : C →+* D') (h : Function.Injective (φ.comp (ψ.comp ι))) :
    Function.Injective ((bc (n := Fin m) φ).comp ((bc (n := Fin m) ψ).comp (bc (n := Fin m) ι))) := by sorry
