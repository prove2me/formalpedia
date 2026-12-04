-- Prove2me | Theorems.hex_ee.hex_9b.Thm_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual
-- name    : GlobalTheory.PerfdLat.OmegaProj.exists_smul_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:18.786369+00:00
-- url     : https://prove2.me/theorems/ee9be840-cc46-5e71-8e9e-f5fdde4b8185
-- title:
--   Omega Proj: exists smul dual
-- statement:
--   The Omega Proj construction uses the exists smul dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L86-L94

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.PerfdLat.OmegaProj.exists_smul_dual {B Y : Type} [CommRing B] [AddCommGroup Y] [Module B Y] {a : B} (ha : IsSMulRegular B a)
    (f : Module.Dual B Y) (hf : ∀ y, ∃ r, a * r = f y) : ∃ g : Module.Dual B Y, ∀ y, a * g y = f y := by sorry
