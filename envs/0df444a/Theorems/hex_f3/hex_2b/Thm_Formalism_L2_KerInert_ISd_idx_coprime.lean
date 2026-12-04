-- Prove2me | Theorems.hex_f3.hex_2b.Thm_Formalism_L2_KerInert_ISd_idx_coprime
-- name    : Formalism.L2.KerInert.ISd.idx_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:16.256643+00:00
-- url     : https://prove2.me/theorems/f32b186e-178b-5862-a0fd-495c71402b5a
-- title:
--   ISd: idx coprime
-- statement:
--   The ISd construction uses the idx coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L203-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L203-L219

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} {D : D7} {N N' : ℕ}

theorem Formalism.L2.KerInert.ISd.idx_coprime [Fact p.Prime] {V : Type*} [AddCommGroup V] (La₁ La₂ : AddSubgroup V) (s : ℕ)
    (hs : Nat.Coprime s p) (hk : ∀ z ∈ La₂, s • z ∈ La₁) (h0 : (La₁.addSubgroupOf La₂).index ≠ 0) :
    Nat.Coprime (La₁.addSubgroupOf La₂).index p := by sorry
