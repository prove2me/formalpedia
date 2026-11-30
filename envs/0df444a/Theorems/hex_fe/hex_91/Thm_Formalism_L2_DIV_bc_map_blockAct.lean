-- Prove2me | Theorems.hex_fe.hex_91.Thm_Formalism_L2_DIV_bc_map_blockAct
-- name    : Formalism.L2.DIV.bc_map_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:58.136329+00:00
-- url     : https://prove2.me/theorems/fe91d60b-6d6e-446d-8397-3a436a24d97e
-- title:
--   DIV: bc map block Act
-- statement:
--   The DIV construction uses the bc map block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L31-L40

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.bc_map_blockAct (g : ι → Matrix (Fin n) (Fin n) K) (P : Pol K ι n) :
    MvPolynomial.map j (Formalism.GradedWeylDivisibility.blockAct K g P) =
      Formalism.GradedWeylDivisibility.blockAct K' (fun τ => (g τ).map j) (MvPolynomial.map j P) := by sorry
