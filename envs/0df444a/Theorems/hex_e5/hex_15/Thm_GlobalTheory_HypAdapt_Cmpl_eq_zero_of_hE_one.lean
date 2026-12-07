-- Prove2me | Theorems.hex_e5.hex_15.Thm_GlobalTheory_HypAdapt_Cmpl_eq_zero_of_hE_one
-- name    : GlobalTheory.HypAdapt.Cmpl.eq_zero_of_hE_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:46:38.82887+00:00
-- url     : https://prove2.me/theorems/e515abf4-4395-5c6d-9d75-4451f5cc329d
-- title:
--   Cmpl: eq zero of h E one
-- statement:
--   The Cmpl construction uses the eq zero of h E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeProjectionCriterion.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeProjectionCriterion.lean#L31-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeProjectionCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.HypAdapt GlobalTheory.HypAdapt.Cmpl
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
omit [NumberField F] [NumberField E]

theorem GlobalTheory.HypAdapt.Cmpl.eq_zero_of_hE_one {k : ℕ} {w : Fin k → E} (h : ∀ u, hE σ (1 : Matrix (Fin k) (Fin k) E) u w = 0) : w = 0 := by sorry
