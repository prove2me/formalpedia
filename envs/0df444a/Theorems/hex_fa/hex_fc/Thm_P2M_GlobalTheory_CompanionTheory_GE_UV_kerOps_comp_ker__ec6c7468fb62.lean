-- Prove2me | Theorems.hex_fa.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_GE_UV_kerOps_comp_ker__ec6c7468fb62
-- name    : P2M_GlobalTheory_CompanionTheory_GE_UV_kerOps_comp_ker__ec6c7468fb62
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:19:31.824235+00:00
-- url     : https://prove2.me/theorems/fafcd071-bd28-5b0b-a168-15d50e413b55
-- title:
--   P2 M Global Theory Companion Theory GE UV ker Ops comp ker  ec6c7468fb62: P2 M Global Theory Companion Theory GE UV ker Ops comp ker  ec6c7468fb62
-- statement:
--   The P2 M Global Theory Companion Theory GE UV ker Ops comp ker  ec6c7468fb62 construction uses the P2 M Global Theory Companion Theory GE UV ker Ops comp ker  ec6c7468fb62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelOperatorsEventuallyGenerate.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelOperatorsEventuallyGenerate.lean#L23-L25

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_4b.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventually
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_25.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV
variable {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)}

theorem P2M_GlobalTheory_CompanionTheory_GE_UV_kerOps_comp_ker__ec6c7468fb62 (hc : ∀ i j e, T i e ≫ T j (e + 1) = T j e ≫ T i (e + 1)) (i : Fin k)
    (e : ℕ) : kerOps hc i e ≫ kerι M T (e + 1) = kerι M T e ≫ T i.castSucc e := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«UV».«kerOps_comp_kerι» := P2M_GlobalTheory_CompanionTheory_GE_UV_kerOps_comp_ker__ec6c7468fb62
