-- Prove2me | Theorems.hex_eb.hex_fa.Thm_P2M_GlobalTheory_Glue_SiegLoc_deriv_sum__51b61d8259a2
-- name    : P2M_GlobalTheory_Glue_SiegLoc_deriv_sum__51b61d8259a2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:15:44.304219+00:00
-- url     : https://prove2.me/theorems/ebfa6e2f-49ff-5a5c-a52f-79d0b3cc7c74
-- title:
--   P2 M Global Theory Glue Sieg Loc deriv sum  51b61d8259a2: P2 M Global Theory Glue Sieg Loc deriv sum  51b61d8259a2
-- statement:
--   The P2 M Global Theory Glue Sieg Loc deriv sum  51b61d8259a2 construction uses the P2 M Global Theory Glue Sieg Loc deriv sum  51b61d8259a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogCoordsUnitValueTwoVariableIntegralExpansion.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogCoordsUnitValueTwoVariableIntegralExpansion.lean#L26-L39

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
open Polynomial GlobalTheory.K5.DlogCoef GlobalTheory.K5.DlogUniq

theorem P2M_GlobalTheory_Glue_SiegLoc_deriv_sum__51b61d8259a2 {n N M : ℕ} (J : Ideal (On p n)) (D : Derivation (O0 p) (On p n) (On p n ⧸ J))
    (cx cy : On p n) (hx : D (xn p n) = Ideal.Quotient.mk J (cx * xn p n))
    (hy : D (yn p n) = Ideal.Quotient.mk J (cy * yn p n)) (a : Fin N → Fin M → O0 p) :
    D (∑ i : Fin N, ∑ j : Fin M,
        algebraMap (O0 p) (On p n) (a i j) * xn p n ^ (i : ℕ) * yn p n ^ (j : ℕ)) =
      Ideal.Quotient.mk J (∑ i : Fin N, ∑ j : Fin M,
        ((i : ℕ) * cx + (j : ℕ) * cy) * algebraMap (O0 p) (On p n) (a i j) * xn p n ^ (i : ℕ) *
          yn p n ^ (j : ℕ)) := by sorry

alias «GlobalTheory».«Glue».«SiegLoc».«deriv_sum'» := P2M_GlobalTheory_Glue_SiegLoc_deriv_sum__51b61d8259a2
