-- Prove2me | Theorems.hex_e2.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowAct_elem_eq
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowAct_elem_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:04.578433+00:00
-- url     : https://prove2.me/theorems/e2d2a38d-2527-5c03-96f8-6dc59b623ca0
-- title:
--   Local Lattice Bases: bw A row Act elem eq
-- statement:
--   The Local Lattice Bases construction uses the bw A row Act elem eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L139-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L139-L154

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable (R : Type) [CommRing R] {r n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowAct_elem_eq (a b : Fin r) (c : R) (f : MvPolynomial (Fin r × Fin n) R) :
    Formalism.GradedWeylDivisibility.rowAct R (1 + Matrix.single b a c) f =
      Polynomial.eval (MvPolynomial.C c) (Formalism.GradedWeylDivisibility.rowGen R a b f) := by sorry
