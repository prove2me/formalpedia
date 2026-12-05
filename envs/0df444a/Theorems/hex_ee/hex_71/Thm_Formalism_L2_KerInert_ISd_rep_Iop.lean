-- Prove2me | Theorems.hex_ee.hex_71.Thm_Formalism_L2_KerInert_ISd_rep_Iop
-- name    : Formalism.L2.KerInert.ISd.rep_Iop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:29.401598+00:00
-- url     : https://prove2.me/theorems/ee71260d-1731-523f-88d4-38174d1cbc40
-- title:
--   ISd: rep Iop
-- statement:
--   The ISd construction uses the rep Iop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L169-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean#L169-L195

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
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
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}

theorem Formalism.L2.KerInert.ISd.rep_Iop {Pt Pt' : VC D N N' → Prop} {F G : VC D N N' → ℂ} {La₁ La₂ : AddSubgroup (VC D N N')}
    (h : Rep lam T Pt F G)
    (hx : ∀ x ∈ La₂, ∀ y, Pt y → Good lam (IO.cf T x y) ∧ Pt' (x + y))
    (hidx : (La₁.addSubgroupOf La₂).index ≠ 0 → Nat.Coprime (La₁.addSubgroupOf La₂).index p) :
    Rep lam T Pt' (Iop D T La₁ La₂ F) G := by sorry
