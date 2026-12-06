-- Prove2me | Theorems.hex_f8.hex_50.Thm_GlobalTheory_EisRestrictDual_matrix_ext_of_hE
-- name    : GlobalTheory.EisRestrictDual.matrix_ext_of_hE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:01:27.375794+00:00
-- url     : https://prove2.me/theorems/f850c226-4806-5555-ac92-bde2b22ce3c9
-- title:
--   Eis Restrict Dual: matrix ext of h E
-- statement:
--   The Eis Restrict Dual construction uses the matrix ext of h E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L93-L102

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.EisRestrictDual.matrix_ext_of_hE {b c : ℕ} {M N : Matrix (Fin b) (Fin c) E}
    (h : ∀ (α : Fin b → E) (β : Fin c → E), (fun i => σ (α i)) ⬝ᵥ (M *ᵥ β) = (fun i => σ (α i)) ⬝ᵥ (N *ᵥ β)) : M = N := by sorry
