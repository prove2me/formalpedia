-- Prove2me | Theorems.hex_fb.hex_5d.Thm_Formalism_L2_DIV_sd_dual_bases
-- name    : Formalism.L2.DIV.sd_dual_bases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:52.64949+00:00
-- url     : https://prove2.me/theorems/fb5dd0a5-8220-53bb-ade7-9c609c60fecf
-- title:
--   DIV: sd dual bases
-- statement:
--   The DIV construction uses the sd dual bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L138-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/StdDual.lean#L138-L182

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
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
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.DIV.sd_dual_bases {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {κ : Type} [Fintype κ] [DecidableEq κ] (b : V →ₗ[K] V →ₗ[K] K) (u v : κ → V)
    (h : ∀ i j, b (u i) (v j) = if i = j then 1 else 0) (x : V) (hx : x ∈ Submodule.span K (Set.range u)) :
    x ∈ Submodule.span (𝓞 K) (Set.range u) ↔
      ∀ y ∈ Submodule.span (𝓞 K) (Set.range v), b x y ∈ (1 : Submodule (𝓞 K) K) := by sorry
