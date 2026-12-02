-- Prove2me | Theorems.hex_fb.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_tensor
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:45:46.950188+00:00
-- url     : https://prove2.me/theorems/fb7222e6-8ec3-4a5d-8c67-b990bd2b1e88
-- title:
--   Local Lattice Bases: substitution tensor
-- statement:
--   The Local Lattice Bases construction uses the substitution tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L646-L650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L646-L650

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_tensor (o : ι → Matrix (Fin N) (Fin N) ℂ) (f : ι → MvPolynomial (Fin N × Fin N) ℂ) :
    subP o (Formalism.L2.Forms.ten f) = Formalism.L2.Forms.ten (fun τ => Formalism.GradedWeylDivisibility.rowAct ℂ (o τ) (f τ)) := by sorry
