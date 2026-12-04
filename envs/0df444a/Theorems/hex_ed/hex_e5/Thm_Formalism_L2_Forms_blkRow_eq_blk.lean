-- Prove2me | Theorems.hex_ed.hex_e5.Thm_Formalism_L2_Forms_blkRow_eq_blk
-- name    : Formalism.L2.Forms.blkRow_eq_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:01:09.664519+00:00
-- url     : https://prove2.me/theorems/ede54edb-350b-546c-9a49-0166dfd14731
-- title:
--   Forms: blk Row eq blk
-- statement:
--   The Forms construction uses the blk Row eq blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrProof.lean#L20-L33

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Forms.blkRow_eq_blk (K : ι → Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    blkRow K P = Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑((Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (K τ)).toLinearMap)) P := by sorry
