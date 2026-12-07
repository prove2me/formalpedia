-- Prove2me | Theorems.hex_ed.hex_9d.Thm_P2M_GlobalTheory_IwaPlace_DualIso_intAE_mul_mem__fab1f32fd7d6
-- name    : P2M_GlobalTheory_IwaPlace_DualIso_intAE_mul_mem__fab1f32fd7d6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:18:52.05792+00:00
-- url     : https://prove2.me/theorems/ed9d14ef-e30e-5718-80ca-bcb22daad9e1
-- title:
--   P2 M Global Theory Iwa Place Dual Iso int AE mul mem  fab1f32fd7d6: P2 M Global Theory Iwa Place Dual Iso int AE mul mem  fab1f32fd7d6
-- statement:
--   The P2 M Global Theory Iwa Place Dual Iso int AE mul mem  fab1f32fd7d6 construction uses the P2 M Global Theory Iwa Place Dual Iso int AE mul mem  fab1f32fd7d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L13-L25

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsotropicDualColumnsSelfDualLatticeAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.DualIso
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_DualIso_intAE_mul_mem__fab1f32fd7d6 {x y : Af D.host.F ⊗[D.host.F] D.host.E} (hx : x ∈ intAE D) (hy : y ∈ intAE D) :
    x * y ∈ intAE D := by sorry

alias «GlobalTheory».«IwaPlace».«DualIso».«intAE_mul_mem'» := P2M_GlobalTheory_IwaPlace_DualIso_intAE_mul_mem__fab1f32fd7d6
