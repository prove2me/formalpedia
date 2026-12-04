-- Prove2me | Theorems.hex_e0.hex_45.Thm_Formalism_L2_Col_sym_sum_split
-- name    : Formalism.L2.Col.sym_sum_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:01:06.128324+00:00
-- url     : https://prove2.me/theorems/e0455ef5-a769-502c-a2b7-f254a8fda821
-- title:
--   Col: sym sum split
-- statement:
--   The Col construction uses the sym sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L166-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L166-L183

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]

theorem Formalism.L2.Col.sym_sum_split {r k rS : ℕ} (M : GL (Fin r) κ) :
    supSum r (SPsym r k rS) (M : Matrix (Fin r) (Fin r) κ) + offSum k rS (M : Matrix (Fin r) (Fin r) κ) =
      Formalism.L2.DIV.edgeSum (Formalism.L2.DIV.symEdge rS k) M := by sorry
