-- Prove2me | Theorems.hex_e3.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowGen_map
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowGen_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:55.862244+00:00
-- url     : https://prove2.me/theorems/e3bd0d10-8d51-54e6-b068-d59e75df5ef2
-- title:
--   Local Lattice Bases: bw A row Gen map
-- statement:
--   The Local Lattice Bases construction uses the bw A row Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L231-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L231-L245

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowGen_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {r n : ℕ} (a b : Fin r)
    (f : MvPolynomial (Fin r × Fin n) R) :
    Polynomial.map (MvPolynomial.map φ) (Formalism.GradedWeylDivisibility.rowGen R a b f) = Formalism.GradedWeylDivisibility.rowGen S a b (MvPolynomial.map φ f) := by sorry
