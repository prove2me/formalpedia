-- Prove2me | Theorems.hex_e0.hex_77.Thm_Formalism_L2_Col_finite_quot_smul
-- name    : Formalism.L2.Col.finite_quot_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:00:02.767554+00:00
-- url     : https://prove2.me/theorems/e077544b-e3c1-557c-b129-d44251989f75
-- title:
--   Col: finite quot smul
-- statement:
--   The Col construction uses the finite quot smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L935-L951
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L935-L951

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Pointwise
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.finite_quot_smul {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (N : Submodule (𝓞 E) W) (hN : N.FG)
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) : Finite (N ⧸ (I • N).comap N.subtype) := by sorry
